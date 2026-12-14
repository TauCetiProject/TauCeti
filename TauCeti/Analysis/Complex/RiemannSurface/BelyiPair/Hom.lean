/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Iso

/-!
# Morphisms of analytic Belyi pairs

A morphism of analytic Belyi pairs `P → Q` is a holomorphic map of surfaces over the sphere
(`TauCeti.AnalyticBelyiPair.Hom`); as for isomorphisms, every continuous map over the sphere is
one. A morphism is a finite holomorphic map, hence surjective, and the degrees multiply along it,
so the degree of `Q` divides that of `P`. A morphism between pairs of the same degree has degree
one, so it is an isomorphism (`TauCeti.AnalyticBelyiPair.Hom.toIso`). A morphism restricts to a
map of the attached covers of `ℂ ∖ {0, 1}`, and so it intertwines the monodromy triples on the
fibres over `1/2`.

## Main declarations

* `TauCeti.AnalyticBelyiPair.Hom`: morphisms of analytic Belyi pairs, with
  `TauCeti.AnalyticBelyiPair.Hom.ofContinuous`, `TauCeti.AnalyticBelyiPair.Hom.surjective`,
  `TauCeti.AnalyticBelyiPair.Hom.degree_β_eq_mul_degree` (degrees multiply),
  `TauCeti.AnalyticBelyiPair.Hom.toIso` (a morphism between pairs of the same degree is an
  isomorphism) and `TauCeti.AnalyticBelyiPair.Hom.semiconj_component_monodromyTriple` (a morphism
  intertwines the monodromy triples).
* `TauCeti.AnalyticBelyiPair.Hom.eq_of_apply_eq`, `TauCeti.AnalyticBelyiPair.Hom.natCard_le_degree`:
  the image of one point over the thrice-punctured sphere determines the morphism. The number of
  morphisms is bounded by the target degree.
* `TauCeti.AnalyticBelyiPair.homPowOne`: the Belyi map, as the unique morphism to the trivial pair.
-/

public noncomputable section

open Function OnePoint Set Topology

open scoped Manifold

universe u v w w'

namespace TauCeti

open RiemannSurface ThricePuncturedSphere

/-- A **morphism of analytic Belyi pairs** `P → Q`: a holomorphic map of Riemann surfaces
`P.X → Q.X` lying over the Riemann sphere, that is, carrying the Belyi map of `Q` back to the
Belyi map of `P`. Every continuous map over the sphere is one
(`TauCeti.AnalyticBelyiPair.Hom.ofContinuous`). -/
structure AnalyticBelyiPair.Hom (P : AnalyticBelyiPair.{u}) (Q : AnalyticBelyiPair.{v}) :
    Type (max u v) where
  /-- The underlying map of Riemann surfaces. -/
  toFun : P.X → Q.X
  /-- The map is holomorphic. -/
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  /-- The map lies over the Riemann sphere. -/
  β_toFun : ∀ x, Q.β (toFun x) = P.β x

namespace AnalyticBelyiPair.Hom

variable {P : AnalyticBelyiPair.{u}} {Q : AnalyticBelyiPair.{v}} {R : AnalyticBelyiPair.{w}}

instance : FunLike (P.Hom Q) P.X Q.X where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[simp]
theorem toFun_eq_coe (f : P.Hom Q) : f.toFun = f :=
  (rfl)

@[ext]
theorem ext {f g : P.Hom Q} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- A morphism of analytic Belyi pairs lies over the Riemann sphere. -/
@[simp]
theorem β_apply (f : P.Hom Q) (x : P.X) : Q.β (f x) = P.β x :=
  f.β_toFun x

/-- A morphism of analytic Belyi pairs lies over the Riemann sphere. -/
theorem β_comp (f : P.Hom Q) : Q.β ∘ f = P.β :=
  funext f.β_apply

/-- A morphism of analytic Belyi pairs is holomorphic. -/
protected theorem mdifferentiable (f : P.Hom Q) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  f.holomorphic

/-- A morphism of analytic Belyi pairs is continuous. -/
@[continuity, fun_prop]
protected theorem continuous (f : P.Hom Q) : Continuous f :=
  f.holomorphic.continuous

/-- Morphisms agreeing at one point over the thrice-punctured sphere are equal. -/
theorem eq_of_apply_eq {f g : P.Hom Q} (x : P.β ⁻¹' range toOnePoint) (h : f x = g x) : f = g :=
  DFunLike.coe_injective <| eq_of_β_of_apply_eq f.continuous g.continuous f.β_apply g.β_apply x h

private theorem nonempty_embedding : Nonempty (P.Hom Q ↪ Fin (degree Q.β)) :=
  nonempty_embedding_fin_degree Hom.continuous β_apply

/-- There are only finitely many morphisms between two analytic Belyi pairs. -/
instance : Finite (P.Hom Q) :=
  Finite.of_injective _ (nonempty_embedding (P := P) (Q := Q)).some.injective

/-- The number of morphisms between analytic Belyi pairs is at most the target degree. -/
theorem natCard_le_degree : Nat.card (P.Hom Q) ≤ degree Q.β := by
  simpa using Nat.card_le_card_of_injective _ (nonempty_embedding (P := P) (Q := Q)).some.injective

/-- **A continuous map over the sphere is a morphism of analytic Belyi pairs**: it is holomorphic
by `TauCeti.AnalyticBelyiPair.mdifferentiable_of_β`. -/
def ofContinuous {f : P.X → Q.X} (hf : Continuous f) (hβ : ∀ x, Q.β (f x) = P.β x) :
    P.Hom Q where
  toFun := f
  holomorphic := mdifferentiable_of_β hf hβ
  β_toFun := hβ

@[simp]
theorem coe_ofContinuous {f : P.X → Q.X} (hf : Continuous f) (hβ : ∀ x, Q.β (f x) = P.β x) :
    ⇑(ofContinuous hf hβ) = f :=
  (rfl)

/-- The identity morphism of an analytic Belyi pair. -/
protected def id (P : AnalyticBelyiPair.{u}) : P.Hom P where
  toFun := id
  holomorphic := mdifferentiable_id
  β_toFun _ := rfl

@[simp]
theorem coe_id : ⇑(Hom.id P) = id :=
  (rfl)

/-- The composite of two morphisms of analytic Belyi pairs. -/
def comp (g : Q.Hom R) (f : P.Hom Q) : P.Hom R where
  toFun := g ∘ f
  holomorphic := g.holomorphic.comp f.holomorphic
  β_toFun x := by simp

@[simp]
theorem coe_comp (g : Q.Hom R) (f : P.Hom Q) : ⇑(g.comp f) = g ∘ f :=
  (rfl)

theorem comp_apply (g : Q.Hom R) (f : P.Hom Q) (x : P.X) : g.comp f x = g (f x) :=
  (rfl)

@[simp]
theorem comp_id (f : P.Hom Q) : f.comp (.id P) = f :=
  (rfl)

@[simp]
theorem id_comp (f : P.Hom Q) : (Hom.id Q).comp f = f :=
  (rfl)

theorem comp_assoc {S : AnalyticBelyiPair.{w'}} (h : R.Hom S) (g : Q.Hom R) (f : P.Hom Q) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  (rfl)

/-- The finite holomorphic map underlying a morphism of analytic Belyi pairs: it takes two
distinct values because the Belyi map of the source does. -/
def toFiniteHolomorphicMap (f : P.Hom Q) : FiniteHolomorphicMap P.X Q.X :=
  .ofMDifferentiable f.holomorphic <|
    let ⟨x, x', h⟩ := P.β.nonconstant
    ⟨x, x', fun hf ↦ h (by rw [← f.β_apply x, ← f.β_apply x']; exact congrArg Q.β hf)⟩

@[simp]
theorem coe_toFiniteHolomorphicMap (f : P.Hom Q) : ⇑f.toFiniteHolomorphicMap = f :=
  FiniteHolomorphicMap.coe_ofMDifferentiable _ _

/-- **A morphism of analytic Belyi pairs is surjective.** -/
theorem surjective (f : P.Hom Q) : Surjective f := by
  simpa using f.toFiniteHolomorphicMap.surjective

/-- **Degrees multiply along a morphism of analytic Belyi pairs**: the degree of the Belyi map of
the source is the degree of the Belyi map of the target times the degree of the morphism. -/
theorem degree_β_eq_mul_degree (f : P.Hom Q) : degree P.β = degree Q.β * degree f := by
  have h := degree_comp Q.β f.toFiniteHolomorphicMap
  rwa [FiniteHolomorphicMap.coe_comp, coe_toFiniteHolomorphicMap, f.β_comp] at h

/-- The degree of the target of a morphism of analytic Belyi pairs divides the degree of the
source. -/
theorem degree_β_dvd (f : P.Hom Q) : degree Q.β ∣ degree P.β :=
  Dvd.intro _ f.degree_β_eq_mul_degree.symm

/-- A morphism of analytic Belyi pairs has degree one exactly when its source and target have the
same degree. -/
theorem degree_eq_one_iff (f : P.Hom Q) : degree f = 1 ↔ degree P.β = degree Q.β := by
  rw [f.degree_β_eq_mul_degree, Nat.mul_eq_left (degree_pos Q.β).ne']

/-- **A morphism between analytic Belyi pairs of the same degree is an isomorphism**: it has
degree one (`TauCeti.AnalyticBelyiPair.Hom.degree_eq_one_iff`), so it is a biholomorphism. -/
def toIso (f : P.Hom Q) (h : degree P.β = degree Q.β) :
    P.Iso Q where
  toDiffeomorph := biholomorphOfDegreeEqOne f.toFiniteHolomorphicMap <| by
    rw [coe_toFiniteHolomorphicMap, f.degree_eq_one_iff]
    exact h
  β_toDiffeomorph x := by
    rw [biholomorphOfDegreeEqOne_toFun, coe_toFiniteHolomorphicMap, f.β_apply]

@[simp]
theorem coe_toIso (f : P.Hom Q) (h : degree P.β = degree Q.β) :
    ⇑(f.toIso h) = f :=
  (biholomorphOfDegreeEqOne_toFun _ _).trans f.coe_toFiniteHolomorphicMap

/-- The map of covers of `ℂ ∖ {0, 1}` underlying a morphism of analytic Belyi pairs: its
restriction to the points over the thrice-punctured sphere, which commutes with the restricted
Belyi maps (`TauCeti.AnalyticBelyiPair.Hom.restrict_restrict`). -/
def restrict (f : P.Hom Q) : C(P.β ⁻¹' range toOnePoint, Q.β ⁻¹' range toOnePoint) :=
  have hf : MapsTo f (P.β ⁻¹' range toOnePoint) (Q.β ⁻¹' range toOnePoint) := fun x hx ↦ by
    rwa [mem_preimage, f.β_apply]
  ⟨hf.restrict f _ _, Continuous.restrict hf f.continuous⟩

@[simp]
theorem coe_restrict_apply (f : P.Hom Q) (x : P.β ⁻¹' range toOnePoint) :
    (f.restrict x : Q.X) = f x :=
  (rfl)

/-- The restriction of a morphism of analytic Belyi pairs is a map of covers over
`ℂ ∖ {0, 1}`. -/
@[simp]
theorem restrict_restrict (f : P.Hom Q) (x : P.β ⁻¹' range toOnePoint) :
    Q.restrict (f.restrict x) = P.restrict x := by
  apply isOpenEmbedding_toOnePoint.injective
  simp only [toOnePoint_apply, AnalyticBelyiPair.coe_restrict_apply, coe_restrict_apply, β_apply]

/-- The restriction of a morphism of analytic Belyi pairs is a map of covers over
`ℂ ∖ {0, 1}`. -/
theorem restrict_comp_restrict (f : P.Hom Q) : Q.restrict ∘ f.restrict = P.restrict :=
  funext f.restrict_restrict

/-- **A morphism of analytic Belyi pairs intertwines the monodromy triples.** Read through
numberings `ν` and `ν'` of the fibres over `1/2`, the map a morphism `f : P → Q` induces between
these fibres carries `σ0`, `σ1` and `σinf` of the monodromy triple of `P` to those of `Q`. -/
theorem semiconj_component_monodromyTriple {n m : ℕ} (f : P.Hom Q)
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin n) (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin m) (j : Fin 3) :
    Semiconj (ν' ∘ fiberMap f.restrict f.restrict_comp_restrict basePt ∘ ν.symm)
      ((P.isCoveringMap_restrict.monodromyTriple ν).component j)
      ((Q.isCoveringMap_restrict.monodromyTriple ν').component j) :=
  P.isCoveringMap_restrict.semiconj_component_monodromyTriple ν Q.isCoveringMap_restrict ν'
    f.restrict f.restrict_comp_restrict j

/-- **Morphisms into a pair of degree one are unique**: the Belyi map of the target is then
injective, and every morphism lies over it. -/
theorem subsingleton_of_degree_eq_one (hQ : degree Q.β = 1) : Subsingleton (P.Hom Q) := by
  have hinj : Injective Q.β := by
    simpa using (biholomorphOfDegreeEqOne Q.β hQ).injective
  exact ⟨fun f g ↦ ext fun x ↦ hinj (by rw [f.β_apply, g.β_apply])⟩

end AnalyticBelyiPair.Hom

namespace AnalyticBelyiPair.Iso

variable {P : AnalyticBelyiPair.{u}} {Q : AnalyticBelyiPair.{v}}

/-- The morphism of analytic Belyi pairs underlying an isomorphism. -/
def toHom (e : P.Iso Q) : P.Hom Q where
  toFun := e
  holomorphic := e.toDiffeomorph.mdifferentiable (by simp)
  β_toFun := e.β_apply

@[simp]
theorem coe_toHom (e : P.Iso Q) : ⇑e.toHom = e :=
  (rfl)

@[simp]
theorem toHom_refl (P : AnalyticBelyiPair.{u}) : (Iso.refl P).toHom = Hom.id P :=
  Hom.ext refl_apply

@[simp]
theorem toHom_trans {R : AnalyticBelyiPair.{w}} (e : P.Iso Q) (e' : Q.Iso R) :
    (e.trans e').toHom = e'.toHom.comp e.toHom :=
  Hom.ext (trans_apply e e')

end AnalyticBelyiPair.Iso

variable {P : AnalyticBelyiPair.{u}} {Q : AnalyticBelyiPair.{v}}

/-- The isomorphism given by a morphism between pairs of the same degree has that morphism as its
underlying morphism. -/
@[simp]
theorem AnalyticBelyiPair.Hom.toHom_toIso (f : P.Hom Q)
    (h : degree P.β = degree Q.β) : (f.toIso h).toHom = f :=
  ext fun x ↦ by simp

/-- The isomorphism given by the morphism underlying an isomorphism is that isomorphism. -/
@[simp]
theorem AnalyticBelyiPair.Iso.toIso_toHom (e : P.Iso Q) :
    e.toHom.toIso e.degree_eq = e :=
  ext fun x ↦ by simp

/-! ### The terminal pair -/

namespace AnalyticBelyiPair

/-- The Belyi map of an analytic Belyi pair, as its morphism to the trivial pair
`pow one_ne_zero`, the identity of the sphere. It is the unique such morphism, so the trivial pair
is terminal. -/
def homPowOne (P : AnalyticBelyiPair.{u}) : P.Hom (pow one_ne_zero) where
  toFun := P.β
  holomorphic := P.β.holomorphic
  β_toFun x := by
    simp only [coe_β_pow, pow_one]
    exact congrFun OnePoint.map_id _

@[simp]
theorem coe_homPowOne (P : AnalyticBelyiPair.{u}) : ⇑P.homPowOne = P.β :=
  (rfl)

/-- **The trivial pair is terminal**: the Belyi map is the unique morphism from an analytic Belyi
pair to the trivial pair, the identity of the sphere. -/
instance (P : AnalyticBelyiPair.{u}) : Unique (P.Hom (pow one_ne_zero)) where
  default := P.homPowOne
  uniq f :=
    have := Hom.subsingleton_of_degree_eq_one (P := P) (degree_β_pow one_ne_zero)
    Subsingleton.elim f _

end AnalyticBelyiPair

end TauCeti
