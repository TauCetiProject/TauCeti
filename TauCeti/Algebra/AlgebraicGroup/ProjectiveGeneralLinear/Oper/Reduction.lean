/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Isomonodromy
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Scalar.Basic
import TauCeti.RingTheory.Derivation.Matrix.CyclicVector

/-!
# Oper reduction for `PGLₙ`

Let `K` be a field of characteristic zero with a nonzero derivation `D`, such as `k⸨t⸩` with `d/dt`.
Every connection on the trivial `PGLₙ`-torsor over `K` is gauge equivalent to an oper, and even to
the companion matrix of a monic scalar operator `Xⁿ + lₙ₋₂ Xⁿ⁻² + ⋯ + l₀`. This is the cyclic-vector
theorem: a connection is given by a matrix `A`, and the iterates of a cyclic vector of `D + A` form
a basis in which the connection matrix is upper Hessenberg with ones on the subdiagonal.

It follows that the comparison functor from the isomonodromy groupoid of `PGLₙ`-opers to the gauge
groupoid of all connections on the trivial torsor is an equivalence. The opers are those of the
general predicate `Derivation.IsOper`, for the diagonal torus and the base of simple roots
`ε_i - ε_(i+1)`. The functor is fully faithful by construction, since the arrows between two opers
are all isomorphisms of their connections. It is not surjective on objects for `n ≥ 2`: the trivial
connection `D` is not an oper. So a quasi-inverse has to choose an oper structure on every
connection.

In characteristic `p` the cyclic-vector theorem fails, and the proof does not apply. For `n = 2` the
reduction holds in every characteristic
(`TauCeti.ProjectiveGeneralLinear.exists_isOper_pointGauge`).

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operIsomonodromyGaugeEquivalence`: the equivalence of the
  isomonodromy groupoid of `PGLₙ`-opers with the gauge groupoid.
* `TauCeti.ProjectiveGeneralLinear.operGaugeIso`: a gauge transformation from an oper to a
  connection, as an isomorphism of the gauge groupoid.
* `TauCeti.ProjectiveGeneralLinear.isoOperIsomonodromyGaugeEquivalenceInverse`: the isomorphism of
  any other quasi-inverse with the chosen one.
* `TauCeti.ProjectiveGeneralLinear.laurentOperIsomonodromyGaugeEquivalence`: the same over the
  punctured formal disc.

## Main results

* `TauCeti.ProjectiveGeneralLinear.exists_isOper_pointGauge_pointOfMatrix`: every connection on the
  trivial `PGLₙ`-torsor is gauge equivalent to an oper.
* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_eq_tangentOfMatrix_operatorCompanion`: it is
  gauge equivalent to the companion matrix of a scalar operator.
* `TauCeti.ProjectiveGeneralLinear.not_surjective_toGaugeGroupoid_obj`: not every connection is an
  oper.

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in Math. 163
  (1970), Ch. II, Lemme 1.3, for cyclic vectors.
* E. Frenkel and X. Zhu, *Any flat bundle on a punctured disc has an oper structure*,
  [arXiv:0811.3186](https://arxiv.org/abs/0811.3186), Theorem 1 for a general reductive group and
  Remark 1 for the relation with cyclic vectors.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §10.1.
-/

public section

open CategoryTheory Derivation Matrix TauCeti.OreExtension
open scoped LaurentSeries

namespace TauCeti.ProjectiveGeneralLinear

universe u v

section Reduction

variable {R : Type u} [CommRing R] {K : Type v} [Field K] [CharZero K] [Algebra R K]
  {D : Derivation R K K}

/-- **Oper reduction for `PGLₙ`.** Over a field of characteristic zero with a nonzero derivation,
every connection on the trivial `PGLₙ`-torsor is gauge equivalent to an oper. -/
theorem exists_isOper_pointGauge_pointOfMatrix (hD : D ≠ 0) {n : ℕ}
    (d : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) K)) :
    ∃ g : GL (Fin n) K, IsOper (D.pointGauge (pointOfMatrix n g) d) := by
  obtain ⟨A, rfl⟩ := tangentOfMatrix_surjective n d
  obtain ⟨g, hg⟩ := exists_isUnitUpperHessenberg_matrixGauge hD A
  refine ⟨g, ?_⟩
  rw [pointGauge_pointOfMatrix_tangentOfMatrix, isOper_tangentOfMatrix_iff]
  exact ⟨hg.isUpperHessenberg, fun j hj ↦ hg.apply_succ hj ▸ isUnit_one⟩

/-- **Connections on the trivial `PGLₙ`-torsor are scalar differential operators**, over a field of
characteristic zero with a nonzero derivation: for `n = m + 1`, every connection is gauge equivalent
to the companion matrix of a monic operator `L = Xⁿ + lₙ₋₂ Xⁿ⁻² + ⋯ + l₀`. The operator depends on
the choice of a gauge transformation to an oper. -/
theorem exists_pointGauge_eq_tangentOfMatrix_operatorCompanion (hD : D ≠ 0) {m : ℕ}
    (d : Derivation R (coordinateHopfAlgebra (m + 1) R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (m + 1) R) K)) :
    ∃ L : D.OperatorRing, (L.natDegree ≤ m + 1 ∧ coeff L (m + 1) = 1 ∧ coeff L m = 0) ∧
      ∃ g : GL (Fin (m + 1)) K, D.pointGauge (pointOfMatrix (m + 1) g) d =
        tangentOfMatrix (m + 1) (D.operatorCompanion m L) := by
  let : Invertible ((m + 1 : ℕ) : K) := invertibleOfNonzero (Nat.cast_ne_zero.2 m.succ_ne_zero)
  obtain ⟨g, hg⟩ := exists_isOper_pointGauge_pointOfMatrix hD d
  obtain ⟨L, ⟨hL, g', -, h⟩, -⟩ := hg.existsUnique_operatorCompanion D
  exact ⟨L, hL, g' * g, by rw [map_mul, Derivation.pointGauge_mul, h]⟩

end Reduction

section Equivalence

variable {R : Type u} [CommRing R] {r : ℕ}
  [Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra (r + 1) R))]
  (e : ∀ i : (diagonalRootBase.{u} r).support,
    R ≃ₗ[R] Derivation.adjointWeightSpace (diagonalTorusCoordinateMap r R).hom
      (Multiplicative.ofAdd (-(diagonalRootDatum.{u} r).root i)))

/-- **Not every connection is an oper**: for `n ≥ 2` the comparison functor from the isomonodromy
groupoid of `PGLₙ`-opers to the gauge groupoid misses the trivial connection. -/
theorem not_surjective_toGaugeGroupoid_obj {B : Type v} [CommRing B] [Nontrivial B] [Algebra R B]
    (D : Derivation R B B) (hr : r ≠ 0) :
    ¬ Function.Surjective (IsomonodromyGroupoid.toGaugeGroupoid D
      (Subtype.val : {A : Derivation R (coordinateHopfAlgebra (r + 1) R)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (r + 1) R) B) //
          Derivation.IsOper e A} → _)).obj := by
  intro h
  obtain ⟨a, ha⟩ := h (GaugeGroupoid.objEquiv D 0)
  obtain ⟨A, rfl⟩ := (IsomonodromyGroupoid.objEquiv D _).surjective a
  rw [IsomonodromyGroupoid.toGaugeGroupoid_obj_objEquiv, EmbeddingLike.apply_eq_iff_eq] at ha
  exact not_isOper_zero hr ((derivationIsOper_iff_isOper e).1 (ha ▸ A.property))

variable {K : Type v} [Field K] [CharZero K] [Algebra R K] {D : Derivation R K K}

/-- **The isomonodromy groupoid of `PGLₙ`-opers is equivalent to the gauge groupoid** of all
connections on the trivial `PGLₙ`-torsor, for `n = r + 1`, over a field of characteristic zero with
a nonzero derivation. The functor sends an oper to its connection. -/
noncomputable def operIsomonodromyGaugeEquivalence (hD : D ≠ 0) :
    D.OperIsomonodromyGroupoid e ≌ D.GaugeGroupoid (coordinateHopfAlgebra (r + 1) R) :=
  let F := IsomonodromyGroupoid.toGaugeGroupoid D
    (Subtype.val : {A : Derivation R (coordinateHopfAlgebra (r + 1) R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (r + 1) R) K) // Derivation.IsOper e A} → _)
  haveI : F.EssSurj := IsomonodromyGroupoid.essSurj_toGaugeGroupoid_iff.mpr fun d ↦ by
    obtain ⟨g, hg⟩ := exists_isOper_pointGauge_pointOfMatrix hD d
    exact ⟨⟨_, (derivationIsOper_iff_isOper e).2 hg⟩, (pointOfMatrix (r + 1) g)⁻¹,
      D.pointGauge_inv_pointGauge _ _⟩
  haveI : F.IsEquivalence := {}
  F.asEquivalence

/-- The equivalence with the gauge groupoid is the comparison functor. -/
@[simp]
theorem operIsomonodromyGaugeEquivalence_functor (hD : D ≠ 0) :
    (operIsomonodromyGaugeEquivalence e hD).functor =
      IsomonodromyGroupoid.toGaugeGroupoid D Subtype.val :=
  (rfl)

/-- The equivalence with the gauge groupoid does not change the gauge transformations. -/
theorem gauge_operIsomonodromyGaugeEquivalence_functor_map (hD : D ≠ 0)
    {a b : D.OperIsomonodromyGroupoid e} (f : a ⟶ b) :
    GaugeGroupoid.gauge ((operIsomonodromyGaugeEquivalence e hD).functor.map f) =
      IsomonodromyGroupoid.gauge f :=
  IsomonodromyGroupoid.gauge_toGaugeGroupoid_map f

section OperGaugeIso

variable {A : {A : Derivation R (coordinateHopfAlgebra (r + 1) R)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (r + 1) R) K) // Derivation.IsOper e A}}
  {d : Derivation R (coordinateHopfAlgebra (r + 1) R)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (r + 1) R) K)}
  {g : WithConv (coordinateHopfAlgebra (r + 1) R →ₐ[R] K)}

/-- A gauge transformation from an oper `A` to a connection `d`, as an isomorphism of the gauge
groupoid from the image of `A` to `d`. -/
noncomputable def operGaugeIso (hD : D ≠ 0) (hg : D.pointGauge g A.val = d) :
    (operIsomonodromyGaugeEquivalence e hD).functor.obj
      (IsomonodromyGroupoid.objEquiv D Subtype.val A) ≅ GaugeGroupoid.objEquiv D d :=
  eqToIso (by simp) ≪≫ asIso (GaugeGroupoid.homMk g hg)

@[simp]
theorem gauge_operGaugeIso_hom (hD : D ≠ 0) (hg : D.pointGauge g A.val = d) :
    GaugeGroupoid.gauge (operGaugeIso e hD hg).hom = g := by
  simp [operGaugeIso]

@[simp]
theorem gauge_operGaugeIso_inv (hD : D ≠ 0) (hg : D.pointGauge g A.val = d) :
    GaugeGroupoid.gauge (operGaugeIso e hD hg).inv = g⁻¹ := by
  rw [← IsIso.Iso.inv_hom, GaugeGroupoid.gauge_inv, gauge_operGaugeIso_hom]

end OperGaugeIso

/-- **Quasi-inverses are unique**: a functor `F` with an isomorphism `β` from its composite with the
comparison functor to the identity is isomorphic to the chosen quasi-inverse. Such an `F` and `β`
are given by a choice of an oper structure on every connection
(`Derivation.IsomonodromyGroupoid.ofGaugeGroupoidCompIso`). -/
noncomputable def isoOperIsomonodromyGaugeEquivalenceInverse (hD : D ≠ 0)
    {F : D.GaugeGroupoid (coordinateHopfAlgebra (r + 1) R) ⥤ D.OperIsomonodromyGroupoid e}
    (β : F ⋙ IsomonodromyGroupoid.toGaugeGroupoid D Subtype.val ≅ 𝟭 _) :
    F ≅ (operIsomonodromyGaugeEquivalence e hD).inverse :=
  Iso.isoCompInverse (H := operIsomonodromyGaugeEquivalence e hD) β ≪≫ Functor.leftUnitor _

/-- The gauge transformations of the isomorphism with the chosen quasi-inverse are determined by
those of `β` and of the counit. -/
theorem gauge_counit_mul_gauge_isoOperIsomonodromyGaugeEquivalenceInverse (hD : D ≠ 0)
    {F : D.GaugeGroupoid (coordinateHopfAlgebra (r + 1) R) ⥤ D.OperIsomonodromyGroupoid e}
    (β : F ⋙ IsomonodromyGroupoid.toGaugeGroupoid D Subtype.val ≅ 𝟭 _)
    (a : D.GaugeGroupoid (coordinateHopfAlgebra (r + 1) R)) :
    GaugeGroupoid.gauge ((operIsomonodromyGaugeEquivalence e hD).counit.app a) *
        IsomonodromyGroupoid.gauge
          ((isoOperIsomonodromyGaugeEquivalenceInverse e hD β).hom.app a) =
      GaugeGroupoid.gauge (β.hom.app a) := by
  rw [← gauge_operIsomonodromyGaugeEquivalence_functor_map e hD, ← GaugeGroupoid.gauge_comp]
  let G := operIsomonodromyGaugeEquivalence e hD
  -- The type of `β` mentions the comparison functor, which is `G.functor` by definition
  -- (`operIsomonodromyGaugeEquivalence_functor`). The simp lemma for `Iso.isoCompInverse` applies
  -- only to an isomorphism whose type mentions `G.functor`, so the identity is proved for those.
  have h (β' : F ⋙ G.functor ≅ 𝟭 _) :
      G.functor.map ((Iso.isoCompInverse β' ≪≫ Functor.leftUnitor _).hom.app a) ≫
        G.counit.app a = β'.hom.app a := by
    simp [Equivalence.fun_inv_map]
  exact congrArg GaugeGroupoid.gauge (h β)

end Equivalence

/-! ### The punctured formal disc -/

section Laurent

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (k : Type u) [CommRing k] {r : ℕ}
  [Module.Projective k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra (r + 1) k))]
  (e : ∀ i : (diagonalRootBase.{u} r).support,
    k ≃ₗ[k] Derivation.adjointWeightSpace (diagonalTorusCoordinateMap r k).hom
      (Multiplicative.ofAdd (-(diagonalRootDatum.{u} r).root i)))
  (K : Type v) [Field K] [CharZero K] [Algebra k K]

/-- **Every connection on the punctured formal disc has an oper structure**, for `PGLₙ`: over a
field `K` of characteristic zero, the isomonodromy groupoid of opers over `K⸨t⸩` is equivalent to
the gauge groupoid of all connections on the trivial torsor. -/
noncomputable def laurentOperIsomonodromyGaugeEquivalence :
    (relativeLaurentSeriesDerivation k K).OperIsomonodromyGroupoid e ≌
      (relativeLaurentSeriesDerivation k K).GaugeGroupoid (coordinateHopfAlgebra (r + 1) k) :=
  haveI : CharZero K⸨X⸩ := HahnSeries.charZero
  operIsomonodromyGaugeEquivalence e fun h ↦ by simpa using congr($h (HahnSeries.single 1 1))

/-- The equivalence over the punctured formal disc is the comparison functor. -/
@[simp]
theorem laurentOperIsomonodromyGaugeEquivalence_functor :
    (laurentOperIsomonodromyGaugeEquivalence k e K).functor =
      IsomonodromyGroupoid.toGaugeGroupoid (relativeLaurentSeriesDerivation k K) Subtype.val :=
  haveI : CharZero K⸨X⸩ := HahnSeries.charZero
  operIsomonodromyGaugeEquivalence_functor e _

end Laurent

end TauCeti.ProjectiveGeneralLinear
