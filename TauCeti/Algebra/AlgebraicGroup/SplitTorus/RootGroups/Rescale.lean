/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scale
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential

/-!
# Rescaling a system of root groups

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and let `x_i : 𝔾ₐ → G` be a system of root groups for `T` and a root datum `P`
(`TauCeti.SplitMaximalTorus.RootGroups`). If `c_i` are units of `R` with `c_{-i} = c_i⁻¹`, then the
homomorphisms `a ↦ x_i(c_i a)` are again a system of root groups for `T` and `P`. This file shows
that there are no others, if `P` is reduced and the cotangent space of `G` at the identity is
projective: the systems of root groups for `T` and `P` are permuted simply transitively by these
families of units.

The reason is that every homomorphism `𝔾ₐ → G` on which `T` acts through the root `α_i` is
`a ↦ x_i(c a)` for a unique `c` in `R`. This holds in every characteristic: such a homomorphism is
determined by its differential, because the multiples `n α_i` with `n ≥ 2` are not weights of `T` on
`Lie G`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.rescale`: the root groups `a ↦ x_i(c_i a)`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_eq_scaleBialgHom_comp_rootHom`: **uniqueness
  of root groups**, for homomorphisms `𝔾ₐ → G` on which `T` acts through a root.
* `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_rescale_eq`: two systems of root groups for the
  same torus and root datum differ by a unique family of units. Both results assume that `P` is
  reduced and that the cotangent space of `G` at the identity is projective.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_rescale_eq_iff` and
  `TauCeti.SplitMaximalTorus.RootGroups.rescale_eq_rescale_iff`: a system whose root groups are
  `a ↦ x_i(c_i a)` is the rescaling by the `c_i`, and the rescaled system determines the `c_i`.
  These need no hypothesis on `P` or on the cotangent space.
* `TauCeti.SplitMaximalTorus.RootGroups.rootHom_comp_eq_scaleBialgHom_comp_iff`: a homomorphism of
  groups maps `x_i(a)` to `x'_k(c a)` if and only if it does so on points.
* `TauCeti.SplitMaximalTorus.RootGroups.rootHom_opposite_comp_eq` and
  `TauCeti.SplitMaximalTorus.RootGroups.mapDomain_weylElement`: a homomorphism of groups which maps
  `x_i` and the coroot `α_i^∨` to a scaled root group and its coroot does the same for `x_{-i}`,
  with the inverse scalar, and for the Weyl elements.
* `TauCeti.SplitMaximalTorus.RootGroups.reflectionPerm_self_eq_of_rootHom_comp_eq` and
  `TauCeti.SplitMaximalTorus.RootGroups.mapDomain_weylElement_of_rootHom_comp_eq`: a homomorphism
  which maps `x_i` and `x_{-i}` to root groups maps them to opposite ones, and it maps the Weyl
  elements of `α_i` to Weyl elements. Here nothing is assumed on the coroots.
* `TauCeti.SplitMaximalTorus.RootGroups.weylElement_mul_weylElement_mul_inv`: if `n_i(1)` conjugates
  `x_j(a)` to `x_{s_i j}(c a)`, then it conjugates `n_j(u)` to `n_{s_i j}(c u)`.
* `TauCeti.SplitMaximalTorus.RootGroups.eq_reflectionPerm_of_weylElement_mul_rootPoints`: over a
  nonzero ring, a root group `x_k` which is conjugate to `x_j` under `n_i(u)`, up to a scalar,
  belongs to the root `s_i α_j`.
* `TauCeti.SplitMaximalTorus.RootGroups.rescale_weylElement`,
  `TauCeti.SplitMaximalTorus.RootGroups.rescale_rootVector` and
  `TauCeti.SplitMaximalTorus.RootGroups.baseChange_rescale`: the Weyl elements, the root vectors and
  the base change of the rescaled system.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 and
  Notations 1.3.
* B. Conrad, *Reductive group schemes*, Theorem 4.1.4.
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
  have hw := (he ▸ hk).eq_of_surjective hj
    ((D.rootHom_surjective j).comp (HopfAlgebra.pointConjugationBialgEquiv _).surjective)
  apply P.root.injective
  rw [P.root_reflectionPerm]
  exact Multiplicative.ofAdd.injective hw

end Opposite

section Rescale

variable (D : T.RootGroups P) (c : ι → Rˣ) (hc : ∀ i, c (P.reflectionPerm i i) = (c i)⁻¹)

/-- **Rescaling a system of root groups** by units `c_i` with `c_{-i} = c_i⁻¹`: the root groups
`a ↦ x_i(c_i a)`. The condition on `c` is what the relation of `SL₂` between opposite root groups
requires. -/
noncomputable def rescale : T.RootGroups P where
  rootHom i := CommHopfAlgCat.ofHom ((scaleBialgHom (c i : R)).comp (D.rootHom i).hom)
  rootHom_surjective i := (scaleBialgHom_surjective (c i).isUnit).comp (D.rootHom_surjective i)
  hasConjugationWeight i := (D.hasConjugationWeight i).scale _
  range_sup_iSup_range_eq_top := (congrArg (_ ⊔ ·) <| iSup_congr fun i ↦
    -- Multiplication by the unit `c i` is an automorphism of `𝔾ₐ`.
    (D.rootHom i).hom.range_dualCotangentMap_bialgEquiv_comp (.ofBialgHom (scaleBialgHom (c i : R))
      (scaleBialgHom (↑(c i)⁻¹ : R)) (by simp) (by simp))).trans D.range_sup_iSup_range_eq_top
  mapDomain_mul_opposite i A _ _ a b u hu := by
    have h := (D.hasOppositeRootRelation i A).scale (c i) ↑(c i)⁻¹
    rw [Units.mul_inv, map_one, mul_one] at h
    rw [hc, corootPoints_def]
    exact BialgHom.hasOppositeRootRelation_one_iff.mp h a b u hu

/-- The root groups of the rescaled system, on coordinate rings. -/
@[simp]
theorem hom_rescale_rootHom (i : ι) :
    ((D.rescale c hc).rootHom i).hom = (scaleBialgHom (c i : R)).comp (D.rootHom i).hom :=
  (rfl)

variable {A : Type*} [CommRing A] [Algebra R A]

/-- On points, the root groups of the rescaled system are `a ↦ x_i(c_i a)`. -/
@[simp]
theorem rescale_rootPoints (i : ι) (a : A) :
    (D.rescale c hc).rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (algebraMap R A (c i) * a)) := by
  rw [rootPoints_ofAdd, hom_rescale_rootHom, mapDomain_scaleBialgHom_comp, rootPoints_ofAdd]

/-- The Weyl elements of the rescaled system: `n_i(u)` is replaced by `n_i(c_i u)`. -/
@[simp]
theorem rescale_weylElement (i : ι) (u : Aˣ) :
    (D.rescale c hc).weylElement i u =
      D.weylElement i (Units.map (algebraMap R A : R →* A) (c i) * u) := by
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply] using
    (D.rescale c hc).mapDomain_weylElement D (f := .id R H) (BialgHom.comp_id _)
      ((BialgHom.comp_id _).trans (D.hom_rescale_rootHom c hc i)) u

/-- The root vectors of the rescaled system are `c_i X_i`. -/
@[simp]
theorem rescale_rootVector (i : ι) :
    (D.rescale c hc).rootVector i = (c i : R) • D.rootVector i := by
  apply Derivation.cotangentLinearEquiv.symm.injective
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := Bialgebra.cotangentMap_surjective R H x
  rw [map_smul, LinearMap.smul_apply, cotangentLinearEquiv_symm_rootVector_apply_cotangentMap,
    cotangentLinearEquiv_symm_rootVector_apply_cotangentMap]
  simp only [hom_rescale_rootHom, BialgHom.comp_apply, coeff_scaleBialgHom, pow_one, smul_eq_mul]

/-- **Rescaling commutes with base change**: the base change of the system rescaled by `c` is the
base change of the system, rescaled by the images of the `c_i`. -/
@[simp]
theorem baseChange_rescale [Module.Projective R (Bialgebra.CotangentSpace R H)] (S : Type u)
    [CommRing S] [Algebra R S] :
    (D.rescale c hc).baseChange S =
      (D.baseChange S).rescale (fun i ↦ Units.map (algebraMap R S : R →* S) (c i))
        fun i ↦ by rw [hc, map_inv] :=
  ext_rootPoints fun i A _ _ a ↦ by
    let _ : Algebra R A := Algebra.compHom A (algebraMap R S)
    have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
    rw [rescale_rootPoints, baseChange_rootPoints, baseChange_rootPoints, rescale_rootPoints]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, ← IsScalarTower.algebraMap_apply]

end Rescale

/-- Rescaling by the trivial family changes nothing. -/
@[simp]
theorem rescale_one (D : T.RootGroups P) : D.rescale 1 (by simp) = D :=
  ext_rootPoints fun i A _ _ a ↦ by simp

/-- Rescaling by `c` and then by `d` is rescaling by `c d`. -/
@[simp]
theorem rescale_rescale (D : T.RootGroups P) (c d : ι → Rˣ)
    (hc : ∀ i, c (P.reflectionPerm i i) = (c i)⁻¹) (hd : ∀ i, d (P.reflectionPerm i i) = (d i)⁻¹) :
    (D.rescale c hc).rescale d hd = D.rescale (c * d) fun i ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, hc, hd, mul_inv] :=
  ext_rootPoints fun i A _ _ a ↦ by simp [mul_assoc]

section Unique

variable (D : T.RootGroups P) {D' : T.RootGroups P}

/-- Two rescalings of a system of root groups are equal only if the families of units are. -/
@[simp]
theorem rescale_eq_rescale_iff {c d : ι → Rˣ} (hc : ∀ i, c (P.reflectionPerm i i) = (c i)⁻¹)
    (hd : ∀ i, d (P.reflectionPerm i i) = (d i)⁻¹) :
    D.rescale c hc = D.rescale d hd ↔ c = d := by
  refine ⟨fun h ↦ funext fun i ↦ Units.ext <|
    scaleBialgHom_comp_injective (D.rootHom_surjective i) ?_, fun h ↦ by subst h; rfl⟩
  simpa only [hom_rescale_rootHom] using congrArg (fun E ↦ (E.rootHom i).hom) h

variable {D} in
/-- A system of root groups is the rescaling of `D` by the units `c_i` if and only if its root
groups are `a ↦ x_i(c_i a)`. The condition `c_{-i} = c_i⁻¹` of `rescale` is then automatic. -/
theorem exists_rescale_eq_iff {c : ι → Rˣ} :
    (∃ hc, D.rescale c hc = D') ↔
      ∀ i, (D'.rootHom i).hom = (scaleBialgHom (c i : R)).comp (D.rootHom i).hom := by
  refine ⟨fun ⟨hc, h⟩ i ↦ by rw [← h, hom_rescale_rootHom], fun h ↦ ⟨fun i ↦ Units.ext ?_, ?_⟩⟩
  · have h' := D'.rootHom_opposite_comp_eq D (i := i) (f := .id R H) (BialgHom.comp_id _)
      ((BialgHom.comp_id _).trans (h i))
    rw [BialgHom.comp_id, h] at h'
    exact scaleBialgHom_comp_injective (D.rootHom_surjective _) h'
  · ext i : 2
    exact CommHopfAlgCat.hom_ext ((D.hom_rescale_rootHom c _ i).trans (h i).symm)

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] [P.IsReduced]

/-- **Uniqueness of root groups.** Let the root datum be reduced and let the cotangent space of `G`
at the identity be projective. Then every homomorphism `x : 𝔾ₐ → G` on which `T` acts through the
root `α_i` is `a ↦ x_i(c a)` for a unique `c` in the base ring. -/
theorem existsUnique_eq_scaleBialgHom_comp_rootHom {i : ι} {x : H →ₐc[R] SymmetricAlgebra R R}
    (hx : x.HasConjugationWeight T.coordinateMap.hom (.ofAdd (P.root i))) :
    ∃! c : R, x = (scaleBialgHom c).comp (D.rootHom i).hom := by
  refine existsUnique_of_exists_of_unique ?_ fun c d hc hd ↦
    scaleBialgHom_comp_injective (D.rootHom_surjective i) (hc.symm.trans hd)
  -- The differential of `x` maps the unit tangent vector to a multiple `c X_i` of the root vector.
  obtain ⟨c, hcx⟩ := (D.rootSpaceEquiv i).surjective
    ⟨_, hx.range_dualCotangentMap_le ⟨Derivation.cotangentLinearEquiv.symm
      (gaTangentLinearEquiv.symm (1 : R)), rfl⟩⟩
  refine ⟨c, hx.eq_of_coeff_one ((D.hasConjugationWeight i).scale c)
    (fun n hn ↦ D.adjointWeightSpace_ofAdd_root_pow_eq_bot i hn) fun a ↦ ?_⟩
  have h := LinearMap.congr_fun (congrArg Subtype.val hcx) (Bialgebra.cotangentMap R H a)
  rw [rootSpaceEquiv_apply_cotangentMap, Derivation.dualCotangentMap_apply_cotangentMap,
    cotangentLinearEquiv_symm_gaTangentLinearEquiv_symm_apply_cotangentMap] at h
  simpa only [BialgHom.comp_apply, coeff_scaleBialgHom, pow_one, smul_eq_mul, mul_one,
    mul_comm c] using h.symm

/-- **Two systems of root groups for the same torus and root datum differ by a unique family of
units.** The root datum is reduced and the cotangent space of `G` at the identity is projective. -/
theorem existsUnique_rescale_eq (D' : T.RootGroups P) :
    ∃! c : ι → Rˣ, ∃ hc, D.rescale c hc = D' := by
  choose c hc using fun i ↦
    (D.existsUnique_eq_scaleBialgHom_comp_rootHom (D'.hasConjugationWeight i)).exists
  choose d hd using fun i ↦
    (D'.existsUnique_eq_scaleBialgHom_comp_rootHom (D.hasConjugationWeight i)).exists
  -- The scalars `c_i` and `d_i` are inverse to each other.
  have hdc (i : ι) : d i * c i = 1 := scaleBialgHom_comp_injective (D.rootHom_surjective i) <| by
    dsimp only
    rw [← scaleBialgHom_comp_scaleBialgHom, BialgHom.comp_assoc, ← hc, ← hd, scaleBialgHom_one,
      BialgHom.id_comp]
  lift c to ι → Rˣ using fun i ↦ .of_mul_eq_one (d i) ((mul_comm _ _).trans (hdc i))
  obtain ⟨hc', h⟩ := exists_rescale_eq_iff.mpr hc
  exact ⟨c, ⟨hc', h⟩, fun e ⟨he, heD⟩ ↦ (D.rescale_eq_rescale_iff he hc').mp (heD.trans h.symm)⟩

end Unique

end TauCeti.SplitMaximalTorus.RootGroups
