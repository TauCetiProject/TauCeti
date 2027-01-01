/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Presented matrix points over the integers

A subgroup of `GLₙ(A)` presented by a fixed integral Hopf ideal inherits entrywise maps of
value rings and a representing equivalence with points of the quotient coordinate algebra.
`IntegralPointsPresentation` records the subgroup and its presentation. Its API supplies these
constructions uniformly, including their functoriality and naturality. An equivalence of value
rings induces an equivalence of presented point groups, using the identity and composition laws
of `IntegralPointsPresentation.map`.

The identity of the quotient coordinate algebra corresponds to the *universal point*
`IntegralPointsPresentation.universalPoint`. Every presented point is its specialization along a
unique ring homomorphism (`IntegralPointsPresentation.existsUnique_map_universalPoint_eq`),
evaluation at the point (`IntegralPointsPresentation.evalRingHom`).

A family of presentations over commutative rings determines a group-valued functor on
commutative `ℤ`-algebras. The quotient coordinate Hopf algebra represents this functor.
Presentations over different universes can be used together in the induced maps of points.

The constructions transport the API of
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor` along the presentation
equalities. The specialization to `ℤ` allows arbitrary ring homomorphisms as value-ring maps.

## Formal provenance

This API is extracted from the functorial-points interfaces of the seven integral carriers:

* `TauCeti.SlStd` ([#5212](https://github.com/TauCetiProject/TauCeti/pull/5212)) and
  `TauCeti.SpStd` ([#5172](https://github.com/TauCetiProject/TauCeti/pull/5172));
* `TauCeti.TypeBSpinCarrier`
  ([#5552](https://github.com/TauCetiProject/TauCeti/pull/5552)) and
  `TauCeti.TypeDSpinCarrier`
  ([#5353](https://github.com/TauCetiProject/TauCeti/pull/5353));
* `TauCeti.E6Minuscule` ([#5265](https://github.com/TauCetiProject/TauCeti/pull/5265)),
  `TauCeti.E6DoubledMinuscule`
  ([#5404](https://github.com/TauCetiProject/TauCeti/pull/5404)), and
  `TauCeti.E7Minuscule` ([#5471](https://github.com/TauCetiProject/TauCeti/pull/5471)).

Those interfaces supplied the declaration order and proof templates consolidated here. The
doubled E₆ and E₇ interfaces followed the E₆ minuscule interface; the E₆ minuscule and type-D
interfaces followed the type-A and type-C interfaces. The type-B interface followed the type-D
spin interface. The earlier type-A and type-C interfaces also drew on
`TauCeti.DynkinType`'s pinned Geck-carrier points API. Their Carter and Jantzen references
remain in the carrier modules, where they describe the underlying group constructions.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear

universe v w z

/-- A matrix subgroup over a value ring, presented by an integral Hopf ideal. -/
abbrev IntegralPointsPresentation (n : ℕ)
    (I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)) (A : Type v) [CommRing A] :=
  {subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) A) //
    subgroup = hopfIdealPointsSubgroup n I A}

namespace IntegralPointsPresentation

noncomputable section

variable {n : ℕ} {I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)}
variable {A : Type v} {B : Type w} {C : Type z}
variable [CommRing A] [CommRing B] [CommRing C]

/-- The map of presented points induced by a homomorphism of value rings. -/
def map (P : IntegralPointsPresentation n I A) (Q : IntegralPointsPresentation n I B)
    (f : A →+* B) : P.val →* Q.val :=
  mapHopfIdealPointsSubgroupCongr n I P.property Q.property f.toIntAlgHom

/-- The map of presented points is the entrywise matrix map. -/
@[simp↓]
theorem coe_map (P : IntegralPointsPresentation n I A) (Q : IntegralPointsPresentation n I B)
    (f : A →+* B) (g : P.val) :
    (P.map Q f g : Matrix.GeneralLinearGroup (Fin n) B) =
      Matrix.GeneralLinearGroup.map f g := by
  simp [map]

/-- The induced map applies the value-ring homomorphism to each matrix coefficient. -/
theorem coe_map_apply (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (f : A →+* B) (g : P.val) (i j : Fin n) :
    ((P.map Q f g : Matrix.GeneralLinearGroup (Fin n) B) : Matrix (Fin n) (Fin n) B) i j =
      f (((g : Matrix.GeneralLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A) i j) := by
  rw [coe_map, Matrix.GeneralLinearGroup.map_apply]

/-- The identity homomorphism induces the identity on presented points. -/
@[simp]
theorem map_id (P : IntegralPointsPresentation n I A) :
    P.map P (RingHom.id A) = MonoidHom.id _ := by
  simp [map]

/-- Maps of presented points compose through any presentation of the intermediate point group.

The intermediate presentation `Q` occurs only on the right, so `simp` cannot infer it. Use
this theorem explicitly, supplying `Q`, rather than as a simplification rule. -/
theorem map_comp (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (S : IntegralPointsPresentation n I C)
    (f : A →+* B) (g : B →+* C) :
    P.map S (g.comp f) = (Q.map S g).comp (P.map Q f) := by
  simp only [map, RingHom.toIntAlgHom_comp]
  exact mapHopfIdealPointsSubgroupCongr_comp n I
    P.property Q.property S.property f.toIntAlgHom g.toIntAlgHom

/-- Specializing a presented point along `f` and then along `g` is specializing it along their
composite `k`. This is `map_comp` on points. -/
theorem map_map_of_comp_eq (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (S : IntegralPointsPresentation n I C)
    {f : A →+* B} {g : B →+* C} {k : A →+* C} (h : g.comp f = k) (x : P.val) :
    Q.map S g (P.map Q f x) = P.map S k x := by
  rw [← h, P.map_comp Q, MonoidHom.comp_apply]

/-- If two ring homomorphisms agree after composition with `f`, their induced point maps
agree on every point in the image of the map induced by `f`. -/
theorem map_map_eq_of_comp_eq (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (S : IntegralPointsPresentation n I C)
    {f : A →+* B} {i j : B →+* C} (h : i.comp f = j.comp f) (x : P.val) :
    Q.map S i (P.map Q f x) = Q.map S j (P.map Q f x) :=
  (P.map_map_of_comp_eq Q S h x).trans (P.map_map_of_comp_eq Q S rfl x).symm

/-- An injective homomorphism of value rings induces an injective map of presented points. -/
theorem map_injective (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (P.map Q f) :=
  mapHopfIdealPointsSubgroupCongr_injective n I P.property Q.property
    (φ := f.toIntAlgHom) (by rwa [RingHom.toIntAlgHom_coe])

/-- An injective homomorphism of value rings detects presented points: an invertible matrix over `A`
is a presented point as soon as its image over `B` is. -/
theorem map_mem_iff_of_injective (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) {f : A →+* B} (hf : Function.Injective f)
    {g : Matrix.GeneralLinearGroup (Fin n) A} :
    Matrix.GeneralLinearGroup.map f g ∈ Q.val ↔ g ∈ P.val := by
  refine ⟨fun hg => ?_, fun hg => P.coe_map Q f ⟨g, hg⟩ ▸ (P.map Q f ⟨g, hg⟩).property⟩
  have hf' : Function.Injective f.toIntAlgHom := by rwa [RingHom.toIntAlgHom_coe]
  have h : Matrix.GeneralLinearGroup.map f g ∈ hopfIdealPointsSubgroup n I B ⊓
      (Matrix.GeneralLinearGroup.map (n := Fin n) f).range :=
    ⟨Q.property ▸ hg, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩
  rw [← f.toIntAlgHom_toRingHom, ← map_hopfIdealPointsSubgroup_eq_inf_range_of_injective n I hf',
    ← P.property, f.toIntAlgHom_toRingHom] at h
  obtain ⟨g', hg', h⟩ := h
  exact Matrix.GeneralLinearGroup.map_injective hf h ▸ hg'

/-- **Reduction kernels are traces of those of `GLₙ`.** Let `f : A →+* B` be injective and
`q : A →+* C` arbitrary, for instance the reduction modulo an ideal. The image over `B` of the
kernel of `q` on presented points consists of the presented points over `B` whose matrix is the
image of a matrix in the kernel of `q` on `GLₙ(A)`. -/
theorem map_ker_map_eq_comap (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (S : IntegralPointsPresentation n I C) {f : A →+* B}
    (hf : Function.Injective f) (q : A →+* C) :
    (P.map S q).ker.map (P.map Q f) =
      ((Matrix.GeneralLinearGroup.map (n := Fin n) q).ker.map
        (Matrix.GeneralLinearGroup.map f)).comap Q.val.subtype := by
  have hker (k : P.val) : k ∈ (P.map S q).ker ↔
      (k : Matrix.GeneralLinearGroup (Fin n) A) ∈ (Matrix.GeneralLinearGroup.map q).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← P.coe_map S, OneMemClass.coe_eq_one]
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, (hker k).mp hk, (P.coe_map Q f k).symm⟩
  · rintro ⟨k, hk, hkg⟩
    have hkP : k ∈ P.val := (P.map_mem_iff_of_injective Q hf).mp (hkg ▸ g.property)
    exact ⟨⟨k, hkP⟩, (hker _).mpr hk, Subtype.ext ((P.coe_map Q f _).trans hkg)⟩

/-- An equivalence of value rings induces an equivalence of presented point groups. -/
def mapEquiv (P : IntegralPointsPresentation n I A) (Q : IntegralPointsPresentation n I B)
    (e : A ≃+* B) : P.val ≃* Q.val :=
  (P.map Q e.toRingHom).toMulEquiv (Q.map P e.symm.toRingHom)
    (by rw [← P.map_comp Q P, RingEquiv.symm_toRingHom_comp_toRingHom, map_id])
    (by rw [← Q.map_comp P Q, RingEquiv.toRingHom_comp_symm_toRingHom, map_id])

/-- The forward map of the value-ring equivalence is the usual map of points. -/
@[simp]
theorem mapEquiv_apply (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (e : A ≃+* B) (g : P.val) :
    P.mapEquiv Q e g = P.map Q (e : A →+* B) g :=
  (rfl)

/-- The underlying homomorphism of the value-ring equivalence is the usual map of points. -/
@[simp]
theorem toMonoidHom_mapEquiv (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (e : A ≃+* B) :
    (P.mapEquiv Q e : P.val →* Q.val) = P.map Q (e : A →+* B) :=
  MonoidHom.ext (P.mapEquiv_apply Q e)

/-- Inverting the value-ring equivalence inverts the induced point-group equivalence. -/
@[simp]
theorem mapEquiv_symm (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (e : A ≃+* B) :
    (P.mapEquiv Q e).symm = Q.mapEquiv P e.symm := by
  ext g
  simp [mapEquiv]

/-- The inverse value-ring map cancels the forward map on presented points. -/
@[simp↓]
theorem map_symm_map (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (e : A ≃+* B) (g : P.val) :
    Q.map P (e.symm : B →+* A) (P.map Q (e : A →+* B) g) = g := by
  simpa only [mapEquiv_symm, mapEquiv_apply] using (P.mapEquiv Q e).symm_apply_apply g

/-- The forward value-ring map cancels the inverse map on presented points. -/
@[simp↓]
theorem map_map_symm (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (e : A ≃+* B) (g : Q.val) :
    P.map Q (e : A →+* B) (Q.map P (e.symm : B →+* A) g) = g := by
  simpa only [mapEquiv_symm, mapEquiv_apply] using (P.mapEquiv Q e).apply_symm_apply g

/-- The inverse and forward value-ring maps compose to the identity homomorphism on points. -/
@[simp]
theorem map_symm_comp_map (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (e : A ≃+* B) :
    (Q.map P (e.symm : B →+* A)).comp (P.map Q (e : A →+* B)) = MonoidHom.id _ := by
  ext1 g
  exact P.map_symm_map Q e g

/-- The forward and inverse value-ring maps compose to the identity homomorphism on points. -/
@[simp]
theorem map_comp_map_symm (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (e : A ≃+* B) :
    (P.map Q (e : A →+* B)).comp (Q.map P (e.symm : B →+* A)) = MonoidHom.id _ := by
  ext1 g
  exact P.map_map_symm Q e g

/-- The inverse and forward induced point equivalences compose to the identity function. -/
@[simp]
theorem coe_mapEquiv_symm_comp_coe_mapEquiv (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (e : A ≃+* B) :
    ⇑(Q.mapEquiv P e.symm) ∘ ⇑(P.mapEquiv Q e) = id := by
  funext g
  simp only [Function.comp_apply, mapEquiv_apply, map_symm_map, id_eq]

/-- The forward and inverse induced point equivalences compose to the identity function. -/
@[simp]
theorem coe_mapEquiv_comp_coe_mapEquiv_symm (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (e : A ≃+* B) :
    ⇑(P.mapEquiv Q e) ∘ ⇑(Q.mapEquiv P e.symm) = id := by
  funext g
  simp only [Function.comp_apply, mapEquiv_apply, map_map_symm, id_eq]

/-- The identity ring equivalence induces the identity on points. -/
@[simp]
theorem mapEquiv_refl (P : IntegralPointsPresentation n I A) :
    P.mapEquiv P (RingEquiv.refl A) = MulEquiv.refl P.val := by
  ext g
  simp

/-- Composing value-ring equivalences composes the induced point-group equivalences. -/
theorem mapEquiv_trans (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (S : IntegralPointsPresentation n I C)
    (e : A ≃+* B) (f : B ≃+* C) :
    P.mapEquiv S (e.trans f) = (P.mapEquiv Q e).trans (Q.mapEquiv S f) := by
  ext g
  simp [RingEquiv.toRingHom_trans, map_comp P Q S]

section Representation

variable {A B : CommAlgCat.{v} ℤ}

/-- At a bundled value algebra, the presentation agrees with its given algebra structure. -/
private theorem subgroup_eq_bundled (P : IntegralPointsPresentation n I A) :
    P.val = hopfIdealPointsSubgroup n I A := by
  rw [P.property]
  congr 1
  exact Subsingleton.elim _ _

/-- Quotient coordinate-algebra points are the presented matrix points. -/
def mulEquiv (P : IntegralPointsPresentation n I A) :
    HopfAlgebra.points
        (R := ℤ) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I) A ≃*
      P.val :=
  (hopfIdealPointsSubgroupMulEquiv n I A).trans
    (MulEquiv.subgroupCongr P.subgroup_eq_bundled).symm

/-- A quotient point is its underlying general-linear point read as a matrix. -/
@[simp↓]
theorem coe_mulEquiv_apply (P : IntegralPointsPresentation n I A)
    (q : HopfAlgebra.points
      (R := ℤ) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I) A) :
    (P.mulEquiv q : Matrix.GeneralLinearGroup (Fin n) A) =
      pointsMulEquiv n (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra ℤ n) I A q) := by
  simp only [mulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_symm_apply]
  exact coe_hopfIdealPointsSubgroupMulEquiv_apply n I A q

/-- A homomorphism `f` to the closed subgroup of `GLₙ` defined by `I`, evaluated at a point and read
as a matrix, is the composite homomorphism to `GLₙ` evaluated at that point. -/
-- Not `@[simp]`: `coe_mulEquiv_apply` already rewrites the left side.
theorem coe_mulEquiv_mapDomain (P : IntegralPointsPresentation n I A) {K : _root_.CommHopfAlgCat ℤ}
    (f : CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I ⟶ K)
    (q : HopfAlgebra.points (R := ℤ) (H := K) A) :
    (P.mulEquiv (f.hom.mapDomain q) : Matrix.GeneralLinearGroup (Fin n) A) =
      pointsMulEquiv n
        ((CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra ℤ n) I ≫ f).hom.mapDomain q) := by
  rw [coe_mulEquiv_apply, CommHopfAlgCat.coe_quotientPointsHom, CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The inverse representing equivalence recovers the ambient point of the underlying matrix. -/
@[simp↓]
theorem quotientPointsHom_mulEquiv_symm (P : IntegralPointsPresentation n I A)
    (g : P.val) :
    CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra ℤ n) I A (P.mulEquiv.symm g) =
      (pointsMulEquiv (R := ℤ) n).symm (g : Matrix.GeneralLinearGroup (Fin n) A) := by
  simp only [mulEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm]
  rw [quotientPointsHom_hopfIdealPointsSubgroupMulEquiv_symm, MulEquiv.subgroupCongr_apply]

/-- The representing equivalence is natural in the value algebra: composing a point with `φ : A → B`
applies `φ` to its matrix. The two value algebras may lie in different universes. -/
theorem mulEquiv_toConv_comp {B : CommAlgCat.{w} ℤ} (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (φ : A →ₐ[ℤ] B)
    (f : CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I →ₐ[ℤ] A) :
    Q.mulEquiv (WithConv.toConv (φ.comp f)) =
      P.map Q φ.toRingHom (P.mulEquiv (WithConv.toConv f)) := by
  apply Subtype.ext
  rw [coe_map, coe_mulEquiv_apply, coe_mulEquiv_apply,
    ← coe_hopfIdealPointsSubgroupMulEquiv_apply, ← coe_hopfIdealPointsSubgroupMulEquiv_apply]
  exact hopfIdealPointsSubgroupMulEquiv_comp n I φ f

/-- The image of the presented points over `A` in those over `B` is the image of the points of the
quotient coordinate algebra, read as matrices. -/
theorem range_map {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (P : IntegralPointsPresentation n I A) (Q : IntegralPointsPresentation n I B) (φ : A →ₐ[ℤ] B) :
    (P.map Q φ.toRingHom).range =
      (AlgHom.mapValue (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I) φ).range.map
        (Q.mulEquiv (A := CommAlgCat.of ℤ B)).toMonoidHom := by
  rw [← MonoidHom.range_comp,
    ← MonoidHom.range_comp_of_surjective _ (P.mulEquiv (A := CommAlgCat.of ℤ A)).toMonoidHom
      (MulEquiv.surjective _)]
  refine congrArg MonoidHom.range (MonoidHom.ext fun q ↦ ?_)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, AlgHom.mapValue_apply]
  exact (P.mulEquiv_toConv_comp (A := CommAlgCat.of ℤ A) (B := CommAlgCat.of ℤ B) Q φ q.ofConv).symm

/-- The generic matrix, read in the quotient coordinate algebra and evaluated at a quotient point,
is the matrix of that point. -/
-- Not `@[simp]`: the quotient map in the left side is not in simp normal form.
theorem map_map_genericMatrix (P : IntegralPointsPresentation n I A)
    (f : CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I →ₐ[ℤ] A) :
    ((genericMatrix ℤ n).map (Ideal.Quotient.mkₐ ℤ I.toIdeal)).map f =
      ((P.mulEquiv (WithConv.toConv f) : Matrix.GeneralLinearGroup (Fin n) A) :
        Matrix (Fin n) (Fin n) A) := by
  -- As a point of `GLₙ`, the point `f` is its composite with the quotient map.
  have h : CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra ℤ n) I A (WithConv.toConv f) =
      WithConv.toConv (f.comp (Ideal.Quotient.mkₐ ℤ I.toIdeal)) := by
    rw [CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv,
      CommHopfAlgCat.hom_mkQuotient, Bialgebra.Quotient.mkBialgHom_toAlgHom]
  rw [coe_mulEquiv_apply, h, pointsMulEquiv_apply, ← map_genericMatrix_eq_coe_pointToGeneralLinear]
  simp only [Matrix.map_map, AlgHom.coe_comp]

/-- **Evaluation at a presented point kills the defining ideal**, for any `ℤ`-algebra structure on
the value ring. -/
theorem generalLinearToPoint_apply_eq_zero {A : Type v} [CommRing A] [Algebra ℤ A]
    (P : IntegralPointsPresentation n I A) (g : P.val) {x : coordinateHopfAlgebra ℤ n}
    (hx : x ∈ I) :
    (generalLinearToPoint (R := ℤ) n (g : Matrix.GeneralLinearGroup (Fin n) A)).ofConv x = 0 :=
  (mem_hopfIdealPointsSubgroup_iff_generalLinearToPoint n I A _).mp
    (subgroup_eq_bundled (A := CommAlgCat.of ℤ A) P ▸ g.property) x hx

/-- **A presented point embeds the quotient coordinate algebra** when no function outside the
defining ideal vanishes at it. -/
theorem ofConv_mulEquiv_symm_injective_of_ker_le (P : IntegralPointsPresentation n I A) (g : P.val)
    (hg : RingHom.ker ((pointsMulEquiv (R := ℤ) n).symm
      (g : Matrix.GeneralLinearGroup (Fin n) A)).ofConv.toRingHom ≤ I.toIdeal) :
    Function.Injective (P.mulEquiv.symm g).ofConv := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine Ideal.Quotient.eq_zero_iff_mem.mpr (hg (RingHom.mem_ker.mpr ?_))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rwa [← P.quotientPointsHom_mulEquiv_symm, CommHopfAlgCat.quotientPointsHom_apply_apply,
    Ideal.Quotient.mkₐ_eq_mk]

/-- **The universal presented point**, with values in the quotient coordinate algebra: the point
corresponding to the identity homomorphism. -/
def universalPoint
    (P : IntegralPointsPresentation n I (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I)) :
    P.val :=
  P.mulEquiv (A := CommAlgCat.of ℤ (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I))
    (WithConv.toConv (AlgHom.id ℤ _))

/-- The matrix of the universal point is the generic matrix, read in the quotient coordinate
algebra. -/
@[simp]
theorem coe_universalPoint
    (P : IntegralPointsPresentation n I (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I)) :
    ((P.universalPoint : Matrix.GeneralLinearGroup (Fin n)
        (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I)) :
      Matrix (Fin n) (Fin n) (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I)) =
      (genericMatrix ℤ n).map (Ideal.Quotient.mkₐ ℤ I.toIdeal) := by
  rw [universalPoint, ← map_map_genericMatrix, AlgHom.coe_id, Matrix.map_id]

/-- Specializing the universal point along `f` gives the point corresponding to `f`. -/
theorem map_universalPoint {A : Type v} [CommRing A] [Algebra ℤ A]
    (P : IntegralPointsPresentation n I (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I))
    (Q : IntegralPointsPresentation n I A)
    (f : CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I →ₐ[ℤ] A) :
    P.map Q f.toRingHom P.universalPoint =
      Q.mulEquiv (A := CommAlgCat.of ℤ A) (WithConv.toConv f) := by
  have h := P.mulEquiv_toConv_comp
    (A := CommAlgCat.of ℤ (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I))
    (B := CommAlgCat.of ℤ A) Q f (AlgHom.id ℤ _)
  rw [AlgHom.comp_id] at h
  rw [universalPoint, h]

/-- The ring homomorphism out of the quotient coordinate algebra corresponding to a presented point:
evaluation of regular functions at the point. -/
def evalRingHom {A : Type v} [CommRing A] (P : IntegralPointsPresentation n I A) (g : P.val) :
    CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I →+* A :=
  ((P.mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv.toRingHom

/-- Evaluation at a presented point is the homomorphism corresponding to it under the representing
equivalence, for any `ℤ`-algebra structure on the value ring. -/
theorem evalRingHom_eq_mulEquiv_symm {A : Type v} [CommRing A] [h : Algebra ℤ A]
    (P : IntegralPointsPresentation n I A) (g : P.val) :
    P.evalRingHom g = ((P.mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv.toRingHom := by
  obtain rfl : h = Ring.toIntAlgebra A := Subsingleton.elim _ _
  rw [evalRingHom]

/-- Every presented point is the specialization of the universal point along evaluation at the
point. -/
@[simp↓]
theorem map_evalRingHom_universalPoint {A : Type v} [CommRing A]
    (P : IntegralPointsPresentation n I (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I))
    (Q : IntegralPointsPresentation n I A) (g : Q.val) :
    P.map Q (Q.evalRingHom g) P.universalPoint = g := by
  rw [evalRingHom, map_universalPoint, WithConv.toConv_ofConv, MulEquiv.apply_symm_apply]

/-- Evaluating the generic matrix, read in the quotient coordinate algebra, at a presented point
gives the matrix of the point. -/
-- Not `@[simp]`: the quotient map in the left side is not in simp normal form.
theorem map_evalRingHom_map_genericMatrix {A : Type v} [CommRing A]
    (P : IntegralPointsPresentation n I A) (g : P.val) :
    ((genericMatrix ℤ n).map (Ideal.Quotient.mkₐ ℤ I.toIdeal)).map (P.evalRingHom g) =
      ((g : Matrix.GeneralLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A) := by
  let U : IntegralPointsPresentation n I
    (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I) := ⟨_, rfl⟩
  conv_rhs => rw [← U.map_evalRingHom_universalPoint P g]
  rw [coe_map, Matrix.GeneralLinearGroup.val_map_apply, coe_universalPoint]

/-- **Every presented point is the specialization of the universal point along a unique
homomorphism** out of the quotient coordinate algebra, evaluation at the point. -/
theorem existsUnique_map_universalPoint_eq {A : Type v} [CommRing A]
    (P : IntegralPointsPresentation n I (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I))
    (Q : IntegralPointsPresentation n I A) (g : Q.val) :
    ∃! f : CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I →+* A,
      P.map Q f P.universalPoint = g := by
  refine ⟨Q.evalRingHom g, P.map_evalRingHom_universalPoint Q g, fun f hf => ?_⟩
  rw [← hf, ← f.toIntAlgHom'_toRingHom, ← AlgHom.toRingHom_eq_coe, map_universalPoint,
    evalRingHom, MulEquiv.symm_apply_apply, WithConv.ofConv_toConv]

/-- Evaluation at a specialization of the universal point is the homomorphism along which it is
specialized. -/
-- Not `@[simp]`: `simp` proves it from `evalRingHom_map` and `evalRingHom_universalPoint`.
theorem evalRingHom_map_universalPoint {A : Type v} [CommRing A]
    (P : IntegralPointsPresentation n I (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I))
    (Q : IntegralPointsPresentation n I A)
    (f : CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I →+* A) :
    Q.evalRingHom (P.map Q f P.universalPoint) = f :=
  (P.existsUnique_map_universalPoint_eq Q _).unique (P.map_evalRingHom_universalPoint Q _) rfl

/-- Evaluation at the universal point is the identity. -/
@[simp]
theorem evalRingHom_universalPoint
    (P : IntegralPointsPresentation n I (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I)) :
    P.evalRingHom P.universalPoint = RingHom.id _ := by
  simpa only [map_id, MonoidHom.id_apply] using P.evalRingHom_map_universalPoint P (RingHom.id _)

/-- Evaluation at a specialized point is evaluation at the point followed by the specialization. -/
@[simp↓]
theorem evalRingHom_map {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    (P : IntegralPointsPresentation n I A) (Q : IntegralPointsPresentation n I B) (f : A →+* B)
    (g : P.val) : Q.evalRingHom (P.map Q f g) = f.comp (P.evalRingHom g) := by
  let U : IntegralPointsPresentation n I
    (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I) := ⟨_, rfl⟩
  rw [← U.evalRingHom_map_universalPoint Q (f.comp (P.evalRingHom g)),
    ← U.map_map_of_comp_eq P Q rfl, map_evalRingHom_universalPoint]

/-- The representing equivalence is natural in the value algebra.

The source presentation occurs only on the right, so this is not a simplification rule. -/
theorem mulEquiv_mapPoints (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (f : A ⟶ B)
    (q : HopfAlgebra.points
      (R := ℤ) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I) A) :
    Q.mulEquiv
        (HopfAlgebra.mapPoints (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I) f q) =
      P.map Q f.hom (P.mulEquiv q) := by
  rw [HopfAlgebra.mapPoints_apply, mulEquiv_toConv_comp P Q, WithConv.toConv_ofConv,
    AlgHom.toRingHom_eq_coe]

end Representation

section Functor

variable (P : ∀ (A : Type v) [CommRing A], IntegralPointsPresentation n I A)

/-- A family of presentations gives a group-valued functor on commutative integer algebras. -/
def functor : CommAlgCat.{v} ℤ ⥤ GrpCat.{v} where
  obj A := GrpCat.of (P A).val
  map f := GrpCat.ofHom ((P _).map (P _) f.hom.toRingHom)
  map_id A := congrArg GrpCat.ofHom ((P A).map_id)
  map_comp f g := congrArg GrpCat.ofHom
    ((P _).map_comp (P _) (P _) f.hom.toRingHom g.hom.toRingHom)

/-- The object part is the chosen subgroup of matrices. -/
@[simp]
theorem functor_obj (A : CommAlgCat.{v} ℤ) :
    (functor P).obj A = GrpCat.of (P A).val :=
  (rfl)

/-- The morphism part is the map of presented points. -/
@[simp]
theorem functor_map {A B : CommAlgCat.{v} ℤ} (f : A ⟶ B) :
    (functor P).map f = eqToHom (functor_obj P A) ≫
      GrpCat.ofHom ((P A).map (P B) f.hom) ≫ eqToHom (functor_obj P B).symm :=
  (rfl)

/-- The quotient coordinate Hopf algebra represents a family of presented matrix point groups. -/
def natIso :
    HopfAlgebra.pointsFunctor
        (R := ℤ) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I) ≅ functor P :=
  NatIso.ofComponents (fun A => (P A).mulEquiv.toGrpIso)
    (by
      intro A B f
      ext q
      exact (P A).mulEquiv_mapPoints (P B) f q)

/-- The forward component of the representing isomorphism is the pointwise equivalence. -/
@[simp↓]
theorem natIso_hom_app_apply (A : CommAlgCat.{v} ℤ)
    (q : HopfAlgebra.points
      (R := ℤ) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I) A) :
    eqToHom (functor_obj P A) ((natIso P).hom.app A q) = (P A).mulEquiv q :=
  (rfl)

/-- The inverse component of the representing isomorphism is the inverse pointwise equivalence. -/
-- Not `@[simp]`: `simp` does not rewrite with it, even as a pre-lemma; use `rw`.
theorem natIso_inv_app_apply (A : CommAlgCat.{v} ℤ) (g : (P A).val) :
    (natIso P).inv.app A (eqToHom (functor_obj P A).symm g) = (P A).mulEquiv.symm g :=
  (rfl)

end Functor

end

end IntegralPointsPresentation

end TauCeti.GeneralLinear
