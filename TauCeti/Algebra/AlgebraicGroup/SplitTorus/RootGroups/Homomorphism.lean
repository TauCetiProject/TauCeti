/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scale
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl

/-!
# Homomorphisms and root groups

Let `G` and `G'` be affine groups of finite type over a commutative ring `R`, with split maximal
tori, root data and systems of root groups `x_i : 𝔾ₐ → G` and `x'_k : 𝔾ₐ → G'`
(`TauCeti.SplitMaximalTorus.RootGroups`). This file is about homomorphisms `φ : G → G'` with
`φ(x_i(a)) = x'_k(c a)` for a scalar `c`. It is not assumed that `φ` maps one torus to the other.
Such a homomorphism is compatible with the root groups of the opposite roots, and with the Weyl
elements `n_i(u) = x_i(u) x_{-i}(-u⁻¹) x_i(u)`, if it is compatible with the coroots, or if it is
known to map `x_{-i}` to some root group of `G'`. Conjugation by a Weyl element is a case of this.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootHom_comp_eq_scaleBialgHom_comp_iff`: a homomorphism of
  groups maps `x_i(a)` to `x'_k(c a)` if and only if it does so on points.
* `TauCeti.SplitMaximalTorus.RootGroups.rootHom_opposite_comp_eq` and
  `TauCeti.SplitMaximalTorus.RootGroups.mapDomain_weylElement`: a homomorphism of groups which maps
  `x_i` and the coroot `α_i^∨` to a scaled root group and its coroot does the same for `x_{-i}`,
  with the inverse scalar, and for the Weyl elements.
* `TauCeti.SplitMaximalTorus.RootGroups.reflectionPerm_self_eq_of_rootHom_comp_eq` and
  `TauCeti.SplitMaximalTorus.RootGroups.mapDomain_weylElement_of_rootHom_comp_eq`: over a nonzero
  ring, a homomorphism which maps `x_i` and `x_{-i}` to root groups maps them to opposite ones, and
  over every ring it maps the Weyl elements of `α_i` to Weyl elements. Here nothing is assumed on
  the coroots.
* `TauCeti.SplitMaximalTorus.RootGroups.weylElement_mul_weylElement_mul_inv`: if `n_i(1)` conjugates
  `x_j(a)` to `x_{s_i j}(c a)`, then it conjugates `n_j(u)` to `n_{s_i j}(c u)`.
* `TauCeti.SplitMaximalTorus.RootGroups.eq_reflectionPerm_of_weylElement_mul_rootPoints`: over a
  nonzero ring, a root group `x_k` which is conjugate to `x_j` under `n_i(u)`, up to a scalar,
  belongs to the root `s_i α_j`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 and
  Notations 1.3, and Exposé XXIII, §6.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

section Hom

variable (D : T.RootGroups P) {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L] {r' : ℕ}
  {ι' Y' : Type*} [AddCommGroup Y'] {T' : SplitMaximalTorus R L r'}
  {Q : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'} (D' : T'.RootGroups Q) {f : L →ₐc[R] H}
  {i : ι} {k : ι'} {c : R}

/-- If a homomorphism `φ : G → G'` satisfies `φ ∘ x_i = x'_k(c ·)`, then `φ(x_i(a)) = x'_k(c a)` on
the points with values in the algebras of every universe. Here `φ` is given by `f` on coordinate
rings. -/
theorem mapDomain_rootPoints_ofAdd
    (h : (D.rootHom i).hom.comp f = (scaleBialgHom c).comp (D'.rootHom k).hom)
    {A : Type*} [CommRing A] [Algebra R A] (a : A) :
    f.mapDomain (D.rootPoints i (.ofAdd a)) =
      D'.rootPoints k (.ofAdd (algebraMap R A c * a)) := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd, ← mapDomain_scaleBialgHom_comp, ← h,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- If a homomorphism `φ : G → G'` satisfies `φ ∘ x_i = x'_k`, then `φ(x_i(a)) = x'_k(a)` on the
points with values in the algebras of every universe. -/
theorem mapDomain_rootPoints_of_rootHom_comp_eq
    (h : (D.rootHom i).hom.comp f = (D'.rootHom k).hom) {A : Type*} [CommRing A] [Algebra R A]
    (a : A) : f.mapDomain (D.rootPoints i (.ofAdd a)) = D'.rootPoints k (.ofAdd a) := by
  simpa using D.mapDomain_rootPoints_ofAdd D' (c := 1) (by simpa using h) a

/-- **Scaled root groups on points.** A homomorphism `φ : G → G'` satisfies `φ ∘ x_i = x'_k(c ·)` if
and only if `φ(x_i(a)) = x'_k(c a)` on the points with values in the algebras in the universe of
`R`. -/
theorem rootHom_comp_eq_scaleBialgHom_comp_iff :
    (D.rootHom i).hom.comp f = (scaleBialgHom c).comp (D'.rootHom k).hom ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
        f.mapDomain (D.rootPoints i (.ofAdd a)) =
          D'.rootPoints k (.ofAdd (algebraMap R A c * a)) := by
  refine ⟨fun h A _ _ a ↦ D.mapDomain_rootPoints_ofAdd D' h a, fun h ↦
    BialgHom.eq_scaleBialgHom_comp_iff.mpr fun A _ _ a ↦ ?_⟩
  -- The criterion takes commutative semirings `A`, and the points of root groups take rings. An
  -- algebra over the ring `R` is a ring, with the given semiring structure.
  let : CommRing A := (algebraMap R A).commSemiringToCommRing
  simpa only [BialgHom.mapDomain_comp, MonoidHom.comp_apply, rootPoints_ofAdd] using h A a

/-- Conjugation by a rational point `g` of `G` carries `x_i` to `a ↦ x_k(c a)` if and only if
`g x_i(a) = x_k(c a) g` on the points with values in the algebras in the universe of `R`. -/
theorem rootHom_comp_pointConjugationBialgEquiv_iff {g : WithConv (H →ₐ[R] R)} {k : ι} :
    (D.rootHom i).hom.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom =
        (scaleBialgHom c).comp (D.rootHom k).hom ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
        AlgHom.mapValue (Algebra.ofId R A) g * D.rootPoints i (.ofAdd a) =
          D.rootPoints k (.ofAdd (algebraMap R A c * a)) *
            AlgHom.mapValue (Algebra.ofId R A) g := by
  rw [D.rootHom_comp_eq_scaleBialgHom_comp_iff D]
  simp only [HopfAlgebra.mapDomain_pointConjugationBialgEquiv, mul_inv_eq_iff_eq_mul]

/-- **Homomorphisms preserve opposite root groups.** If a homomorphism `φ : G → G'` over a nonzero
ring satisfies `φ ∘ x_i = x'_k` and `φ ∘ x_{-i} = x'_l`, then `l = -k`. Nothing is assumed on the
coroots. -/
theorem reflectionPerm_self_eq_of_rootHom_comp_eq [Nontrivial R] {l : ι'}
    (hk : (D.rootHom i).hom.comp f = (D'.rootHom k).hom)
    (hl : (D.rootHom (P.reflectionPerm i i)).hom.comp f = (D'.rootHom l).hom) :
    Q.reflectionPerm k k = l := by
  obtain ⟨m, _⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have h := (D.hasOppositeRootRelation i (AlgebraicClosure (R ⧸ m))).comp f
  rw [hk, hl] at h
  exact D'.reflectionPerm_self_eq_of_hasOppositeRootRelation one_ne_zero h

/-- **Homomorphisms which match two opposite root groups match the Weyl elements.** If
`φ ∘ x_i = x'_k` and `φ ∘ x_{-i}` is a root group of `G'`, then `φ(n_i(u)) = n'_k(u)`. In
`mapDomain_weylElement` the hypothesis is on the coroots instead. -/
theorem mapDomain_weylElement_of_rootHom_comp_eq {l : ι'}
    (hk : (D.rootHom i).hom.comp f = (D'.rootHom k).hom)
    (hl : (D.rootHom (P.reflectionPerm i i)).hom.comp f = (D'.rootHom l).hom)
    {A : Type*} [CommRing A] [Algebra R A] (u : Aˣ) :
    f.mapDomain (D.weylElement i u) = D'.weylElement k u := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · have := Module.subsingleton R A
    exact Subsingleton.elim _ _
  simp only [weylElement_def, map_mul, D.mapDomain_rootPoints_of_rootHom_comp_eq D' hk,
    D.mapDomain_rootPoints_of_rootHom_comp_eq D' hl,
    D.reflectionPerm_self_eq_of_rootHom_comp_eq D' hk hl]

end Hom

section Opposite

variable (D : T.RootGroups P) {i : ι} {c : Rˣ}

/-- **Homomorphisms on opposite root groups.** Let `φ : G → G'` be a homomorphism of groups with
root groups `x_i` and `x'_k`, such that `φ ∘ α_i^∨ = α'_k^∨` and `φ(x_i(a)) = x'_k(c a)` for a unit
`c`. Then `φ(x_{-i}(a)) = x'_{-k}(c⁻¹ a)`. Here `φ` is given by `f` on coordinate rings. -/
theorem rootHom_opposite_comp_eq {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L] {r' : ℕ}
    {ι' Y' : Type*} [AddCommGroup Y'] {T' : SplitMaximalTorus R L r'}
    {Q : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'} (D' : T'.RootGroups Q) {k : ι'}
    {f : L →ₐc[R] H}
    (hl : (T.cocharacter P (P.coroot i)).comp f = T'.cocharacter Q (Q.coroot k))
    (hx : (D.rootHom i).hom.comp f = (scaleBialgHom (c : R)).comp (D'.rootHom k).hom) :
    (D.rootHom (P.reflectionPerm i i)).hom.comp f =
      (scaleBialgHom (↑c⁻¹ : R)).comp (D'.rootHom (Q.reflectionPerm k k)).hom := by
  have h := (D.hasOppositeRootRelation i (LaurentPolynomial R)).comp f
  rw [hl, hx] at h
  exact BialgHom.HasOppositeRootRelation.right_unique (a := 1) (by simpa using h)
    (by simpa using (D'.hasOppositeRootRelation k (LaurentPolynomial R)).scale c ↑c⁻¹)

/-- **Homomorphisms on Weyl elements.** Under the hypotheses of `rootHom_opposite_comp_eq`, the
homomorphism `φ` sends the Weyl element `n_i(u)` to `n'_k(c u)`. -/
theorem mapDomain_weylElement {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L] {r' : ℕ}
    {ι' Y' : Type*} [AddCommGroup Y'] {T' : SplitMaximalTorus R L r'}
    {Q : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'} (D' : T'.RootGroups Q) {k : ι'}
    {f : L →ₐc[R] H}
    (hl : (T.cocharacter P (P.coroot i)).comp f = T'.cocharacter Q (Q.coroot k))
    (hx : (D.rootHom i).hom.comp f = (scaleBialgHom (c : R)).comp (D'.rootHom k).hom)
    {A : Type*} [CommRing A] [Algebra R A] (u : Aˣ) :
    f.mapDomain (D.weylElement i u) =
      D'.weylElement k (Units.map (algebraMap R A : R →* A) c * u) := by
  have hy := D.rootHom_opposite_comp_eq D' hl hx
  simp only [weylElement_def, map_mul, D.mapDomain_rootPoints_ofAdd D' hx,
    D.mapDomain_rootPoints_ofAdd D' hy, mul_neg, mul_inv, Units.val_mul, ← map_inv, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- **Weyl elements of conjugate roots.** If `n_i(1) x_j(a) n_i(1)⁻¹ = x_{s_i j}(c a)` for a unit
`c`, then `n_i(1) n_j(u) n_i(1)⁻¹ = n_{s_i j}(c u)`. -/
theorem weylElement_mul_weylElement_mul_inv {j : ι}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
      D.weylElement i (1 : Aˣ) * D.rootPoints j (.ofAdd a) =
        D.rootPoints (P.reflectionPerm i j) (.ofAdd (algebraMap R A c * a)) * D.weylElement i 1)
    {A : Type*} [CommRing A] [Algebra R A] (u : Aˣ) :
    D.weylElement i (1 : Aˣ) * D.weylElement j u * (D.weylElement i 1)⁻¹ =
      D.weylElement (P.reflectionPerm i j) (Units.map (algebraMap R A : R →* A) c * u) := by
  have hn : AlgHom.mapValue (Algebra.ofId R A) (D.weylElement i (1 : Rˣ)) = D.weylElement i 1 := by
    rw [mapValue_weylElement, map_one]
  rw [← hn, ← HopfAlgebra.mapDomain_pointConjugationBialgEquiv]
  refine D.mapDomain_weylElement D ?_
    (D.rootHom_comp_pointConjugationBialgEquiv_iff.mpr fun B _ _ b ↦ by
      rw [mapValue_weylElement, map_one, h]) u
  rw [← BialgHom.conjCocharacter_def, conjCocharacter_cocharacter_weylElement,
    P.coroot_reflectionPerm]

/-- **The root group conjugate to `x_j` under a Weyl element is that of `s_i α_j`.** If
`n_i(u) x_j(a) n_i(u)⁻¹ = x_k(d a)` over a nonzero ring, then `α_k = s_i α_j`. -/
theorem eq_reflectionPerm_of_weylElement_mul_rootPoints [Nontrivial R] {j k : ι} {u : Rˣ} {d : R}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A),
      AlgHom.mapValue (Algebra.ofId R A) (D.weylElement i u) * D.rootPoints j (.ofAdd a) =
        D.rootPoints k (.ofAdd (algebraMap R A d * a)) *
          AlgHom.mapValue (Algebra.ofId R A) (D.weylElement i u)) :
    k = P.reflectionPerm i j := by
  -- The torus acts on the conjugate of `x_j` through `s_i α_j`, and on `x_k` through `α_k`.
  have hj := (D.hasConjugationWeight j).comp_pointConjugationBialgEquiv
    (n := D.weylElement i u) (by rw [weylElement_inv]; exact D.conjugatesBy_weylElement i (-u))
  have hk := (D.hasConjugationWeight k).scale d
  have he := D.rootHom_comp_pointConjugationBialgEquiv_iff.mpr h
  have hsurj : Function.Surjective ((D.rootHom j).hom.comp
      (HopfAlgebra.pointConjugationBialgEquiv (D.weylElement i u)).toBialgHom) := by
    rw [BialgHom.coe_comp]
    exact (D.rootHom_surjective j).comp (HopfAlgebra.pointConjugationBialgEquiv_surjective _)
  have hw := (he ▸ hk).eq_of_surjective hj hsurj
  have hs : (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      (RootPairing.Equiv.reflection P i)).toMonoidHom (.ofAdd (P.root j)) =
        .ofAdd (P.root (P.reflectionPerm i j)) := by
    rw [MulEquiv.coe_toMonoidHom, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply, ← Multiplicative.ofAdd_smul,
      RootPairing.Equiv.reflection_smul, P.root_reflectionPerm]
  exact P.root.injective (Multiplicative.ofAdd.injective (hw.trans hs))

end Opposite

end TauCeti.SplitMaximalTorus.RootGroups
