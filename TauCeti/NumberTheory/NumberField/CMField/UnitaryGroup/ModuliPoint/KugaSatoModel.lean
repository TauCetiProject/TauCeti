/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Tower
public import TauCeti.AlgebraicGeometry.Frobenius.Congruence
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Charted
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.Tangent.Polynomial
public import TauCeti.AlgebraicGeometry.GroupAction.GaloisCovering
public import TauCeti.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.LinearAlgebra.Matrix.Charpoly.MarkedReflection
public import TauCeti.NumberTheory.NumberField.CMField.SafePlace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Tau
public import TauCeti.NumberTheory.NumberField.CMType.LocalTerm

/-!
# Models of Kuga-Sato type

Let `E` be a CM field with CM type `Φ`, a base embedding `φ₀ ∈ Φ` and a CM subfield `K₀`
(imaginary quadratic in the applications), let `R ⊆ E` be an `𝓞_E`-subalgebra, `𝔑` an ideal of
`𝓞_E` and `K(𝔑)` the principal level in the unitary similitudes. A **model of Kuga-Sato type** is
a Hecke tower for the pair `(K(𝔑), GU⁺)` in the schemes over `R`, over the finite sets of pairs
`(𝔞, g)` of a nonzero integer `𝔞` of `E` and `g ∈ GU⁺`, with the properties that the counts of
fixed points and the cohomology use:

* the base `Z` is smooth and proper over `R`, and the covers `W_i` are reduced and projective;
* `p_1 : W_i ⟶ Z` is a Galois covering with group `Δ_i`;
* the complex points of `W_i` are the `[a]_i` for the moduli points `a`, with
  `p_1 [a]_i = p_1 [b]_i` if and only if `a ≅ b` at level `K(𝔑)`, and `m_α (p_g [a]_i) =
  p_1 [a (g, α)]_i` for endomorphisms `m_α` of `Z`;
* at a fixed point `a (g, α) ≅ a` the local term is a tangent polynomial of `(p_1, m_α ∘ p_g)`;
* the legs at the Hecke elements at a safe place satisfy the congruence relation.

"Model" names this list of properties. It is not a model over `R` of a given variety.

The complex points are formed along `φ₀ : R → ℂ`, with the functor of points
`TauCeti.pointsAlong` of schemes over `R` along a ring homomorphism. The Hecke elements at a place
`w` are formed with the central scalars `c_w` of `K₀`, and the element `β₀` of `𝓞_{K₀}` and the
ideal `𝔑` determine the safe places (`TauCeti.IsSafePlace β₀ 𝔑 w`) at which the congruence
relation is asked.

## Main definitions

* `TauCeti.KugaSatoModel`: models of Kuga-Sato type.

## Main results

* `TauCeti.SchemeAction.IsGaloisCovering.existsUnique_pointsAlong_map_app_eq`: for a Galois
  covering of schemes over `R`, two points along `f : R → k`, `k` a field of characteristic zero,
  with the same image differ by a unique element of the group.
* `TauCeti.KugaSatoModel.exists_isLevelIso_of_app_leg_eq`: an equation `m_α (p_g x) = p_1 x` at a
  complex point `x` of a cover comes from an isomorphism `a (g, α) ≅ a` of a moduli point.
* `TauCeti.KugaSatoModel.app_leg_one_app_deck`, `TauCeti.KugaSatoModel.existsUnique_app_deck_eq`:
  the deck group preserves the fibres of `p_1` on complex points and is simply transitive on them.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), chapters 3, 7 and 8.

## Attribution

Adapted from `New.Variety.Model` in `src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann
Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
The fields on legs, translations and deck groups are those of `TauCeti.HeckeTower`. There the Hecke
elements at a place are formed from chosen representatives; here the congruence relation is required
for every choice.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsLocalRing Matrix Matrix.GeneralLinearGroup Module NumberField Opposite
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti

universe u

/-- **Points of a Galois covering.** Let `c : W ⟶ Z` be a morphism of schemes over `R` that is a
Galois covering with the group `Δ` acting through `a`. Two points of `W` along `f : R → k`, for a
field `k` of characteristic zero, with the same image under `c` differ by a unique `δ ∈ Δ`. -/
theorem SchemeAction.IsGaloisCovering.existsUnique_pointsAlong_map_app_eq {R k : Type u}
    [CommRing R] [Field k] [CharZero k] (f : R →+* k) {W Z : Over (Spec (CommRingCat.of R))}
    {c : W ⟶ Z} {Δ : Type*} [Group Δ] [Finite Δ] {a : Δ →* Aut W}
    (hc : SchemeAction.IsGaloisCovering c.left (((Over.forget _).mapAut W).comp a))
    {x y : ((pointsAlong f).obj W).obj (.of k k)}
    (h : ((pointsAlong f).map c).app _ x = ((pointsAlong f).map c).app _ y) :
    ∃! δ : Δ, ((pointsAlong f).map (a δ).asIso.hom).app _ x = y := by
  let _ := f.toAlgebra
  -- a point along `f` is a morphism from `Spec k` over `Spec R`
  let x' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R k))) ⟶ W := x
  let y' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R k))) ⟶ W := y
  rw [pointsAlong_map_app_apply, pointsAlong_map_app_apply] at h
  simp only [pointsAlong_map_app_apply]
  obtain ⟨δ, hδ, hδ'⟩ := hc.existsUnique_comp_eq_of_comp_eq k x'.left y'.left
    (congrArg Over.Hom.left h)
  exact ⟨δ, Over.OverMorphism.ext hδ, fun ε hε ↦ hδ' ε (congrArg Over.Hom.left hε)⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- A **model of Kuga-Sato type** over an `𝓞_E`-subalgebra `R` of `E`: a Hecke tower of schemes
over `R` for the principal level `K(𝔑)` in the unitary similitudes, whose complex points are the
moduli points with marked vectors indexed by `ι`, with the properties listed below. The CM field
`K₀` defines the central scalars `c_w` of the Hecke elements in the congruence relation, and
`β₀ ∈ 𝓞_{K₀}` together with `𝔑` defines the safe places (`TauCeti.IsSafePlace β₀ 𝔑 w`) at which it
is asked. -/
structure KugaSatoModel (Φ : CMType E) (φ₀ : Φ) (n : Type*) [Fintype n] [DecidableEq n]
    (ι : Type*) [Fintype ι] {K₀ : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀] [Algebra K₀ E]
    (β₀ : 𝓞 K₀) (𝔑 : Ideal (𝓞 E)) (R : Subalgebra (𝓞 E) E) extends
    HeckeTower (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑)
      (Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) (Over (Spec (CommRingCat.of R))) where
  /-- The relative dimension of `Z` over `R`. -/
  dimension : ℕ
  /-- `Z` is smooth over `R` of relative dimension `dimension`. -/
  smooth : SmoothOfRelativeDimension dimension base.hom
  /-- `Z` is proper over `R`. -/
  proper : IsProper base.hom
  /-- `W_i` is projective over `R`. -/
  projective (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) :
    TauCeti.AlgebraicGeometry.IsProjective (cover i).hom
  /-- `W_i` is reduced. -/
  isReduced (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) : IsReduced (cover i).left
  /-- The leg at `1` is a Galois covering with group `Δ_i`. -/
  isGaloisCovering (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) :
    SchemeAction.IsGaloisCovering (leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _)).left
      (((Over.forget _).mapAut (cover i)).comp (deck i))
  /-- The endomorphism `m_α` of `Z` of a family `α` of integers of `E`. -/
  mulMap (α : ι → 𝓞 E) : base ⟶ base
  /-- The complex point `[a]_i` of `W_i` of a moduli point `a`. -/
  point (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) : ModuliPoint Φ φ₀ n ι →
    ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (cover i)).obj (.of ℂ ℂ)
  /-- Every complex point of `W_i` is some `[a]_i`. -/
  point_surjective (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) :
    Function.Surjective (point i)
  /-- `p_1 [a]_i = p_1 [b]_i` if and only if `a` and `b` are isomorphic at level `K(𝔑)`. -/
  point_eq_iff (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) (a b : ModuliPoint Φ φ₀ n ι) :
    ((pointsAlong _).map (leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _ (point i a) =
        ((pointsAlong _).map (leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _ (point i b) ↔
      ∃ z : GL n E, ModuliPoint.IsLevelIso (similitudePrincipalLevel E n 𝔑) z a b
  /-- `m_α (p_g [a]_i) = p_1 [a (g, α)]_i` for `g ∈ GU⁺` with `g K(𝔑) ∈ s_i`. -/
  point_act (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) (g : unitarySimilitudesPlus E n)
    (hg : ((g : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ∈ legIndices i)
    (α : ι → 𝓞 E) (a : ModuliPoint Φ φ₀ n ι) :
    ((pointsAlong _).map (leg i ((g : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _) ≫ mulMap α)).app _
        (point i a) =
      ((pointsAlong _).map (leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _
        (point i (a.act g α))
  /-- Let `z ∈ GL_n(E)` have separable characteristic polynomial and be an isomorphism
  `a (g, α) ≅ a` at level `K(𝔑)`, where `g K(𝔑) ∈ s_i` and the reflection of `a` is the marked
  reflection of `z` at `j`. Then the local term at `j` is a tangent polynomial of `p_1` and
  `m_α ∘ p_g` at `[a]_i`. -/
  isTangentPoly (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n))
    (g : unitarySimilitudesPlus E n)
    (hg : ((g : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ∈ legIndices i)
    (α : ι → 𝓞 E) (a : ModuliPoint Φ φ₀ n ι) (z : GL n E) (j : n)
    (hz : (z : Matrix n n E).charpoly.Separable) (ha : a.reflection = markedReflection z φ₀ j)
    (hza : ModuliPoint.IsLevelIso (similitudePrincipalLevel E n 𝔑) z (a.act g α) a) :
    FunctorOfPoints.IsTangentPoly dimension
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
        (leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _)))
      ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).map
        (leg i ((g : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _) ≫ mulMap α))
      (point i a) (localTerm Φ φ₀ α (z : Matrix n n E).charpoly j)
  /-- The congruence relation at a safe place `w` with residue field of order `q = p ^ f`. Let `ϖ`
  be a uniformizer with image `π` in `E_w` and, for each subspace `U` of `k_wⁿ`, let `γ_U` be the
  image of an integral `A` with `A B = ϖ 1` for an integral `B` and `ker Ā = U`. If the cosets of
  the Hecke elements `g_U = c_w^{-r} j_w(γ_Uᵀ)`, `r = dim U`, lie in `s_i`, their legs satisfy the
  congruence relation with coefficients `(-1)^r q^{r (r - 1) / 2}` and Frobenius exponents
  `(|n| - r) f`, modulo every set that contains the image of `w`. -/
  frobeniusCongruence {w : HeightOneSpectrum (𝓞 E)} (hw : IsSafePlace β₀ 𝔑 w)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (n → ResidueField (w.adicCompletionIntegers E)) → GL n (w.adicCompletion E))
    (hγ : ∀ U, ∃ A B : Matrix n n (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n))
    (hi : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (n → ResidueField (w.adicCompletionIntegers E)), ((heckeElement K₀ hw.conjPlace_ne π
      (finrank (ResidueField (w.adicCompletionIntegers E)) U) (γ U) : GL n 𝔸ᶠ[E]) :
        GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ∈ legIndices i)
    (𝔭 : Set R) (h𝔭 : ∀ c ∈ w.asIdeal, algebraMap (𝓞 E) R c ∈ 𝔭) {p f : ℕ} [Fact p.Prime]
    (hq : Nat.card (ResidueField (w.adicCompletionIntegers E)) = p ^ f) :
    letI := Fintype.ofFinite (Submodule (ResidueField (w.adicCompletionIntegers E))
      (n → ResidueField (w.adicCompletionIntegers E)))
    TauCeti.AlgebraicGeometry.FrobeniusCongruence (R := CommRingCat.of R)
      (I := Submodule (ResidueField (w.adicCompletionIntegers E))
        (n → ResidueField (w.adicCompletionIntegers E)))
      (fun U ↦ (-1) ^ finrank (ResidueField (w.adicCompletionIntegers E)) U *
        ((p : ℤ) ^ f) ^ (finrank (ResidueField (w.adicCompletionIntegers E)) U).choose 2)
      𝔭 p
      (fun U ↦ (Fintype.card n - finrank (ResidueField (w.adicCompletionIntegers E)) U) * f)
      fun U ↦ leg i ((heckeElement K₀ hw.conjPlace_ne π
        (finrank (ResidueField (w.adicCompletionIntegers E)) U) (γ U) : GL n 𝔸ᶠ[E]) : _ ⧸ _)

namespace KugaSatoModel

attribute [instance] smooth proper projective isReduced

variable {Φ : CMType E} {φ₀ : Φ} {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀] [Algebra K₀ E] {β₀ : 𝓞 K₀}
  {𝔑 : Ideal (𝓞 E)} {R : Subalgebra (𝓞 E) E} (T : KugaSatoModel Φ φ₀ n ι β₀ 𝔑 R)

/-- **Fixed points come from isomorphisms.** If `m_α (p_g x) = p_1 x` for a complex point `x` of
`W_i`, then `x = [a]_i` for a moduli point `a` with an isomorphism `a (g, α) ≅ a` at level
`K(𝔑)`. -/
theorem exists_isLevelIso_of_app_leg_eq {i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)}
    {g : unitarySimilitudesPlus E n}
    (hg : ((g : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ∈ T.legIndices i)
    {α : ι → 𝓞 E}
    {x : ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj (.of ℂ ℂ)}
    (hx : ((pointsAlong _).map
        (T.leg i ((g : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _) ≫ T.mulMap α)).app _ x =
      ((pointsAlong _).map (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _ x) :
    ∃ (a : ModuliPoint Φ φ₀ n ι) (z : GL n E), T.point i a = x ∧
      ModuliPoint.IsLevelIso (similitudePrincipalLevel E n 𝔑) z (a.act g α) a := by
  obtain ⟨a, rfl⟩ := T.point_surjective i x
  rw [T.point_act i g hg] at hx
  obtain ⟨z, hz⟩ := (T.point_eq_iff i _ _).1 hx
  exact ⟨a, z, rfl, hz⟩

/-- The leg at `1` does not change when a complex point is moved by the deck group. -/
theorem app_leg_one_app_deck (i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)) (δ : T.deckGroup i)
    (x : ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj (.of ℂ ℂ)) :
    ((pointsAlong _).map (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _
        (((pointsAlong _).map (T.deck i δ).asIso.hom).app _ x) =
      ((pointsAlong _).map (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _ x := by
  conv_rhs => rw [← T.deck_comp_leg_one i δ, Functor.map_comp, NatTrans.comp_app,
    types_comp_apply]

/-- **The deck group is simply transitive on the fibres of the leg at `1`** on complex points. -/
theorem existsUnique_app_deck_eq {i : Finset ((𝓞 E)⁰ × unitarySimilitudesPlus E n)}
    {x y : ((pointsAlong ((φ₀ : E →+* ℂ).comp (algebraMap R E))).obj (T.cover i)).obj (.of ℂ ℂ)}
    (h : ((pointsAlong _).map (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _ x =
      ((pointsAlong _).map (T.leg i ((1 : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E] ⧸ _))).app _ y) :
    ∃! δ : T.deckGroup i, ((pointsAlong _).map (T.deck i δ).asIso.hom).app _ x = y :=
  (T.isGaloisCovering i).existsUnique_pointsAlong_map_app_eq _ h

end KugaSatoModel

end TauCeti
