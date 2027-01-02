/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.OppositeRootRelation
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Root groups of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
and let `P` be a root datum whose weight lattice is the character lattice of `T`. A *system of root
groups* consists of a closed immersion `x_i : 𝔾ₐ → G` for every root `α_i` of `P`, such that

* `t x_i(a) t⁻¹ = x_i(α_i(t) a)`,
* `Lie G` is the sum of `Lie T` and the images of the differentials of the `x_i`, and
* `x_i(a) x_{-i}(b) = x_{-i}(b / (1 + ab)) α_i^∨(1 + ab) x_i(a / (1 + ab))` if `1 + ab` is a unit.

The definition does not ask that `G` is smooth, reductive or connected. For a split reductive group
scheme in the sense of [SGA 3, Exposé XXII, Définition 1.13] and its root datum, the `x_i` are the
exponential maps of a choice of paired generators of the root spaces of `α_i` and `-α_i`, by
[SGA 3, Exposé XXII, Théorème 1.1 and Notations 1.3]. That theorem is not proved here.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups`: a system of root groups.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints`: the homomorphism `x_i` on points.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_injective`: `x_i` is injective on points.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_inr`: the differential of `x_i` on dual-number
  points.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_range_mapValue_iff`: the point `x_i(b)` comes
  from a homomorphism of rings exactly when `b` does.
* `TauCeti.SplitMaximalTorus.RootGroups.pointsHom_cocharacter_mul_rootPoints`: the cocharacter of a
  coweight acts on a root group through the pairing of the root with the coweight.
* `TauCeti.SplitMaximalTorus.RootGroups.corootPoints_mul_rootPoints` and
  `TauCeti.SplitMaximalTorus.RootGroups.commutatorElement_corootPoints_rootPoints`: the case of a
  coroot, and the commutator of a coroot and a root group.
* `TauCeti.SplitMaximalTorus.RootGroups.conjugate_rootPoints`: conjugation by the generic point of
  the cocharacter of `ψ` multiplies the parameter of `x_i` by the power `t ^ ⟨α_i, ψ⟩`.
* `TauCeti.SplitMaximalTorus.RootGroups.hasOppositeRootRelation` and
  `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mul_opposite`: the relation between opposite root
  groups, for algebras in any universe.
* `TauCeti.SplitMaximalTorus.RootGroups.opposite_mul_rootPoints`: the same relation in the other
  order.
* `TauCeti.SplitMaximalTorus.RootGroups.corootPoints_mem_of_range_rootPoints_le`: a group of points
  which contains two opposite root groups contains the values of the coroot.
* `TauCeti.SplitMaximalTorus.RootGroups.range_sup_iSup_range_rootPoints_eq_top_iff`: the torus and
  the root groups generate the points of `G` exactly when they do so after an identification of
  these points with another group, for instance a group of matrices.
* `TauCeti.SplitMaximalTorus.RootGroups.map_rootHom_reflectionPerm_comp_eq`: homomorphisms from `G`
  which agree on `T` and `x_i` agree on `x_{-i}`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XX, Théorème 2.1 (the relation
  between opposite root groups), and Exposé XXII, Théorème 1.1 and Notations 1.3.
* B. Conrad, *Reductive group schemes*, Theorem 4.1.4 (the root groups) and Theorem 4.2.6 (the same
  relation).
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]

/-- A system of root groups for a split maximal torus `T` and a root datum on its character
lattice: a closed immersion `x_i : 𝔾ₐ → G` for every root, on which `T` acts through the root,
such that `Lie G` is the sum of `Lie T` and the images of the differentials of the `x_i`, and
opposite root groups satisfy the relation of `SL₂`. -/
@[ext]
structure RootGroups (T : SplitMaximalTorus R H r)
    (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) where
  /-- The root group `x_i : 𝔾ₐ → G`, on coordinate rings. -/
  rootHom : ι → (H ⟶ AdditiveGroup.coordinateHopfAlgebra R)
  /-- Every root group is a closed subgroup. -/
  rootHom_surjective : ∀ i, Function.Surjective (rootHom i).hom
  /-- The torus acts on a root group through the root: `t x_i(a) t⁻¹ = x_i(α_i(t) a)`. -/
  hasConjugationWeight : ∀ i,
    (rootHom i).hom.HasConjugationWeight T.coordinateMap.hom (.ofAdd (P.root i))
  /-- `Lie G` is the sum of `Lie T` and the images of the differentials of the root groups. -/
  range_sup_iSup_range_eq_top : LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) ⊔
    ⨆ i, LinearMap.range (Derivation.dualCotangentMap (rootHom i).hom) = ⊤
  /-- The relation between opposite root groups. Use `RootGroups.rootPoints_mul_opposite`. -/
  mapDomain_mul_opposite : ∀ (i : ι) (A : Type u) [CommRing A] [Algebra R A] (a b : A) (c : Aˣ),
    (c : A) = 1 + a * b →
    (rootHom i).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) *
        (rootHom (P.reflectionPerm i i)).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) =
      (rootHom (P.reflectionPerm i i)).hom.mapDomain
          (gaPointsMulEquiv.symm (.ofAdd (↑c⁻¹ * b))) *
        T.corootPoints P i c *
        (rootHom i).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑c⁻¹ * a)))

namespace RootGroups

variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

/-- Transport of a system of root groups along an equality of split maximal tori does not change the
root groups. -/
@[simp]
theorem rootHom_eqRec {T' : SplitMaximalTorus R H r} (h : T = T') (i : ι) :
    (h ▸ D : T'.RootGroups P).rootHom i = D.rootHom i := by
  subst h
  rfl

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The root group `x_i : 𝔾ₐ → G` on `A`-points. -/
noncomputable def rootPoints (i : ι) : Multiplicative A →* WithConv (H →ₐ[R] A) :=
  (D.rootHom i).hom.mapDomain.comp (gaPointsMulEquiv (R := R)).symm.toMonoidHom

/-- The point `x_i(a)` is the image of the point `a` of `𝔾ₐ`. -/
theorem rootPoints_ofAdd (i : ι) (a : A) :
    D.rootPoints i (.ofAdd a) =
      (D.rootHom i).hom.mapDomain ((gaPointsMulEquiv (R := R)).symm (.ofAdd a)) :=
  (rfl)

/-- The group of points `x_i(A)` is the image of the group of all `A`-points of `𝔾ₐ`. -/
theorem range_rootPoints (i : ι) :
    (D.rootPoints (A := A) i).range = ((D.rootHom i).hom.mapDomain (A := A)).range := by
  rw [rootPoints, MonoidHom.range_comp_of_surjective _ _ (MulEquiv.surjective _)]

/-- A root group is injective on `A`-points. -/
theorem rootPoints_injective (i : ι) : Function.Injective (D.rootPoints (A := A) i) := by
  rw [rootPoints, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact (BialgHom.mapDomain_injective_of_surjective _ (D.rootHom_surjective i)).comp
    (gaPointsMulEquiv (R := R)).symm.injective

/-- The torus acts on a root group through the root: `t x_i(a) = x_i(α_i(t) a) t`. -/
theorem mapDomain_mul_rootPoints (i : ι)
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) (a : A) :
    T.coordinateMap.hom.mapDomain t * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (t.ofConv (MonoidAlgebra.single (.ofAdd (P.root i)) 1) * a)) *
        T.coordinateMap.hom.mapDomain t := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd]
  exact (D.hasConjugationWeight i).mapDomain_mul_mapDomain t a

/-- The cocharacter `λ_y` of a coweight `y` acts on a root group through the pairing:
`λ_y(c) x_i(a) = x_i(c ^ ⟨α_i, y⟩ a) λ_y(c)`. -/
theorem pointsHom_cocharacter_mul_rootPoints (i : ι) (y : Y) (c : Aˣ) (a : A) :
    Cocharacter.pointsHom A (T.cocharacter P y) c * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (↑(c ^ P.toLinearMap (P.root i) y) * a)) *
        Cocharacter.pointsHom A (T.cocharacter P y) c := by
  have h := P.toLinearMap.pairing_coweightCocharacter (.ofAdd (P.root i)) y
  rw [toAdd_ofAdd] at h
  rw [cocharacter_def, rootPoints_ofAdd, rootPoints_ofAdd, ← h]
  exact (D.hasConjugationWeight i).pointsHom_mul_mapDomain _ c a

/-- A coroot acts on a root group through the pairing:
`α_j^∨(c) x_i(a) = x_i(c ^ ⟨α_i, α_j^∨⟩ a) α_j^∨(c)`. -/
theorem corootPoints_mul_rootPoints (i j : ι) (c : Aˣ) (a : A) :
    T.corootPoints P j c * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (↑(c ^ P.pairing i j) * a)) * T.corootPoints P j c := by
  rw [corootPoints_def, pointsHom_cocharacter_mul_rootPoints, P.root_coroot_eq_pairing]

/-- **Conjugation of a root group by a cocharacter of the torus.** If `λ` is the cocharacter of `ψ`,
then `λ(t) x_i(a) λ(t)⁻¹ = x_i(t ^ ⟨α_i, ψ⟩ a)` over Laurent polynomials in `t`. -/
theorem conjugate_rootPoints (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    (i : ι) (a : A) :
    Cocharacter.conjugate A (T.coordinateMap.hom.cocharacter ψ) (D.rootPoints i (.ofAdd a)) =
      D.rootPoints i (.ofAdd (LaurentPolynomial.T
        (DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ) * LaurentPolynomial.C a)) := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd]
  exact (D.hasConjugationWeight i).conjugate_mapDomain ψ a

open scoped commutatorElement in
/-- The commutator of a value of a coroot and a point of a root group:
`[α_j^∨(c), x_i(a)] = x_i((c ^ ⟨α_i, α_j^∨⟩ - 1) a)`. -/
theorem commutatorElement_corootPoints_rootPoints (i j : ι) (c : Aˣ) (a : A) :
    ⁅T.corootPoints P j c, D.rootPoints i (.ofAdd a)⁆ =
      D.rootPoints i (.ofAdd ((↑(c ^ P.pairing i j) - 1) * a)) := by
  rw [commutatorElement_def, D.corootPoints_mul_rootPoints, mul_inv_cancel_right, sub_one_mul]
  simp [sub_eq_add_neg]

/-- The root groups are natural in the ring of values. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side.
theorem mapValue_rootPoints {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (i : ι)
    (a : A) :
    AlgHom.mapValue φ (D.rootPoints i (.ofAdd a)) = D.rootPoints i (.ofAdd (φ a)) := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm]

/-- **The differential of a root group on dual-number points**: `x_i(ε a) = 1 + ε a X_i`, where the
root vector `X_i` is the image of the unit tangent vector of `𝔾ₐ`. -/
theorem rootPoints_inr (i : ι) (a : A) :
    D.rootPoints i (.ofAdd (TrivSqZeroExt.inr a : DualNumber A)) =
      (a • derivationComp (B := A) (D.rootHom i).hom
        (gaTangentLinearEquiv.symm 1)).dualNumberPoint := by
  rw [rootPoints_ofAdd, ← dualNumberPoint_gaTangentLinearEquiv_symm,
    Derivation.mapDomain_dualNumberPoint, derivationComp_eq_smul, LinearEquiv.apply_symm_apply]

/-- Let `φ : A → B` be a homomorphism of `R`-algebras. The point `x_i(b)` of `G(B)` comes from
`G(A)` exactly when `b` comes from `A`, since `x_i` is a closed immersion. -/
theorem rootPoints_mem_range_mapValue_iff {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (i : ι) {b : B} :
    D.rootPoints i (.ofAdd b) ∈ (AlgHom.mapValue (H := H) φ).range ↔ b ∈ φ.range := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨_, (D.mapValue_rootPoints φ i a).trans ?_⟩⟩
  · -- Evaluate at a function on `G` which restricts to the coordinate of `𝔾ₐ`.
    obtain ⟨h, hh⟩ := D.rootHom_surjective i (SymmetricAlgebra.ι R R 1)
    refine ⟨g.ofConv h, ?_⟩
    have := congrArg (fun x ↦ x.ofConv h) hg
    simpa [rootPoints_ofAdd, hh, AlgHom.mapValue_apply] using this
  · exact congrArg _ (congrArg _ ha)

/-- **Opposite root groups satisfy the relation of `SL₂`** for points with values in every
commutative `R`-algebra, with the coroot `α_i^∨` as cocharacter. Use
`RootGroups.rootPoints_mul_opposite` for the equation between points. -/
theorem hasOppositeRootRelation (i : ι) (A : Type*) [CommRing A] [Algebra R A] :
    (D.rootHom i).hom.HasOppositeRootRelation (D.rootHom (P.reflectionPerm i i)).hom
      (T.cocharacter P (P.coroot i)) (1 : A) := by
  -- The field of `RootGroups` concerns algebras in the universe of `R`. Apply it to the universal
  -- ring `R[U, V][(1 + UV)⁻¹]`.
  have h : (D.rootHom i).hom.HasOppositeRootRelation (D.rootHom (P.reflectionPerm i i)).hom
      (T.cocharacter P (P.coroot i)) (algebraMap R (Localization.Away
        (1 + .C 1 * (.X 0 * .X 1) : MvPolynomial (Fin 2) R)) 1) := by
    rw [map_one (algebraMap R _), BialgHom.hasOppositeRootRelation_one_iff]
    intro u v p hp
    simpa only [corootPoints_def] using D.mapDomain_mul_opposite i _ u v p hp
  simpa only [map_one] using h.of_localizationAway (Algebra.ofId R A)

/-- **Opposite root groups.** If `1 + ab` is a unit `c`, then
`x_i(a) x_{-i}(b) = x_{-i}(b / c) α_i^∨(c) x_i(a / c)`. -/
theorem rootPoints_mul_opposite (i : ι) (a b : A) (c : Aˣ) (hc : (c : A) = 1 + a * b) :
    D.rootPoints i (.ofAdd a) * D.rootPoints (P.reflectionPerm i i) (.ofAdd b) =
      D.rootPoints (P.reflectionPerm i i) (.ofAdd (↑c⁻¹ * b)) * T.corootPoints P i c *
        D.rootPoints i (.ofAdd (↑c⁻¹ * a)) := by
  simpa only [rootPoints_ofAdd, corootPoints_def] using
    BialgHom.hasOppositeRootRelation_one_iff.mp (D.hasOppositeRootRelation i A) a b c hc

/-- **Opposite root groups, in the other order.** If `1 + ab` is a unit `c`, then
`x_{-i}(b) x_i(a) = x_i(a / c) α_i^∨(c)⁻¹ x_{-i}(b / c)`. -/
theorem opposite_mul_rootPoints (i : ι) (a b : A) (c : Aˣ) (hc : (c : A) = 1 + a * b) :
    D.rootPoints (P.reflectionPerm i i) (.ofAdd b) * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (↑c⁻¹ * a)) * (T.corootPoints P i c)⁻¹ *
        D.rootPoints (P.reflectionPerm i i) (.ofAdd (↑c⁻¹ * b)) := by
  have h := congrArg (·⁻¹) <| D.rootPoints_mul_opposite i (-a) (-b) c (by rw [hc]; ring)
  simpa only [mul_inv_rev, ← map_inv, ← ofAdd_neg, neg_neg, mul_neg, mul_assoc] using h

/-- A group of points which contains `x_i(A)` and `x_{-i}(A)` contains the values of the coroot
`α_i^∨`. -/
theorem corootPoints_mem_of_range_rootPoints_le (i : ι) {K : Subgroup (WithConv (H →ₐ[R] A))}
    (hi : (D.rootPoints (A := A) i).range ≤ K)
    (hi' : (D.rootPoints (A := A) (P.reflectionPerm i i)).range ≤ K) (c : Aˣ) :
    T.corootPoints P i c ∈ K := by
  have hx (a : A) : D.rootPoints i (.ofAdd a) ∈ K := hi ⟨_, rfl⟩
  have hy (a : A) : D.rootPoints (P.reflectionPerm i i) (.ofAdd a) ∈ K := hi' ⟨_, rfl⟩
  have h := D.rootPoints_mul_opposite i (c - 1 : A) 1 c (by ring)
  rw [← mul_inv_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul] at h
  rw [← h]
  exact mul_mem (inv_mem (hy _)) (mul_mem (mul_mem (hx _) (hy _)) (inv_mem (hx _)))

/-- Let `e` identify the points of `G` over `A` with a group `G'`, the torus with the image of a
homomorphism `f`, and the root groups with the images of homomorphisms `x i`. Then the torus and the
root groups generate the points of `G` if and only if the images of `f` and the `x i` generate
`G'`. -/
theorem range_sup_iSup_range_rootPoints_eq_top_iff {G' : Type*} [Group G']
    (e : WithConv (H →ₐ[R] A) ≃* G') {f : (Fin r → Aˣ) →* G'} {x : ι → Multiplicative A →* G'}
    (hf : ∀ q, e (T.coordinateMap.hom.mapDomain q) =
      f fun i ↦ SplitTorus.pointsMulEquiv q (ULift.up i))
    (hx : ∀ i a, e (D.rootPoints i a) = x i a) :
    (T.coordinateMap.hom.mapDomain (A := A)).range ⊔ ⨆ i, (D.rootPoints (A := A) i).range = ⊤ ↔
      f.range ⊔ ⨆ i, (x i).range = ⊤ := by
  have hT : (T.coordinateMap.hom.mapDomain (A := A)).range.map e.toMonoidHom = f.range := by
    let E := (SplitTorus.pointsMulEquiv (R := R)).trans
      (MulEquiv.arrowCongr (Equiv.ulift.{u} (α := Fin r)) (.refl Aˣ))
    have hE (q) : E q = fun i ↦ SplitTorus.pointsMulEquiv q (ULift.up i) := by
      ext i
      simp only [E, MulEquiv.trans_apply, MulEquiv.arrowCongr_apply, Equiv.ulift_symm_apply,
        MulEquiv.refl_apply]
    apply SetLike.coe_injective
    rw [Subgroup.coe_map, MonoidHom.coe_range, MonoidHom.coe_range, MulEquiv.coe_toMonoidHom,
      ← Set.range_comp, ← E.surjective.range_comp f]
    exact congrArg Set.range (funext fun q ↦ (hf q).trans (congrArg f (hE q).symm))
  have hX (i) : (D.rootPoints (A := A) i).range.map e.toMonoidHom = (x i).range := by
    rw [MonoidHom.map_range]
    exact congrArg _ (MonoidHom.ext (hx i))
  rw [← hT, ← iSup_congr hX, ← Subgroup.map_iSup, ← Subgroup.map_sup]
  have he : (⊤ : Subgroup (WithConv (H →ₐ[R] A))).map e.toMonoidHom = ⊤ :=
    Subgroup.map_top_of_surjective _ e.surjective
  rw [← he, (Subgroup.map_injective (f := e.toMonoidHom) e.injective).eq_iff]

section Hom

variable {S B : Type*} [CommRing S] [Algebra R S] [Semiring B] [Bialgebra S B]

/-- **A homomorphism is determined on `x_{-i}` by its values on `T` and `x_i`.** If two
homomorphisms from `G_S` to an affine monoid over `S` agree on `T_S` and on the root group `x_i`,
then they agree on `x_{-i}`. -/
theorem map_rootHom_reflectionPerm_comp_eq {f g : B →ₐc[S] S ⊗[R] H}
    (hT : (Bialgebra.TensorProduct.map (.id S S) T.coordinateMap.hom).comp f =
      (Bialgebra.TensorProduct.map (.id S S) T.coordinateMap.hom).comp g) {i : ι}
    (hi : (Bialgebra.TensorProduct.map (.id S S) (D.rootHom i).hom).comp f =
      (Bialgebra.TensorProduct.map (.id S S) (D.rootHom i).hom).comp g) :
    (Bialgebra.TensorProduct.map (.id S S) (D.rootHom (P.reflectionPerm i i)).hom).comp f =
      (Bialgebra.TensorProduct.map (.id S S) (D.rootHom (P.reflectionPerm i i)).hom).comp g := by
  -- Write the constant `1` as the image of a unit of `S`.
  have h₁ : (D.rootHom i).hom.HasOppositeRootRelation (D.rootHom (P.reflectionPerm i i)).hom
      (T.cocharacter P (P.coroot i)) (algebraMap S (LaurentPolynomial S) (1 : Sˣ)) := by
    simpa only [Units.val_one, map_one] using D.hasOppositeRootRelation i (LaurentPolynomial S)
  have h := h₁.baseChange (S := S)
  have hl : ((T.cocharacter P (P.coroot i)).baseChangeCocharacter S).comp f =
      ((T.cocharacter P (P.coroot i)).baseChangeCocharacter S).comp g := by
    rw [cocharacter_def, ← BialgHom.cocharacter_id_comp, BialgHom.baseChangeCocharacter_comp,
      BialgHom.comp_assoc, hT, BialgHom.comp_assoc]
  have hf := h.comp f
  have hg := h.comp g
  rw [hl, BialgHom.comp_assoc, hi, ← BialgHom.comp_assoc] at hf
  have he := hf.right_unique hg
  ext a
  exact (gaScalarTensorBialgEquiv (k := R) (K := S)).injective (DFunLike.congr_fun he a)

end Hom

end RootGroups

end TauCeti.SplitMaximalTorus
