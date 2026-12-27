/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.KZero
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Scale
import TauCeti.Algebra.Star.Matrix.UnitaryConjugacy
import TauCeti.Algebra.Star.Pi
import TauCeti.Data.Matrix.StarLift

/-!
# Lifting `K₀`-maps out of finite-dimensional C⋆-algebras

Let `F = ∀ i, CStarMatrix (n i) (n i) ℂ` be a finite direct sum of full complex matrix algebras,
and let `B` be a star algebra over `ℂ` whose matrix projections satisfy cancellation, for instance
a finite-dimensional C⋆-algebra. Then `⋆`-homomorphisms `F → B` are classified by their maps on
`K₀`.

* **Existence.** A homomorphism `α : K₀(F) → K₀(B)` is induced by a `⋆`-homomorphism `F → B`
  exactly when it maps the scale of `K₀(F)` into the scale of `K₀(B)`. It is enough that `α` be
  positive and map the class `[1]` of the unit into the scale. When `B` is unital, `α` is induced
  by a unital `⋆`-homomorphism exactly when it is positive and maps `[1]` to `[1]`.
* **Uniqueness.** Two `⋆`-homomorphisms `F → B` into a unital `B` induce the same map on `K₀`
  exactly when they are conjugate by a unitary of `B`.

For existence, `α` sends the classes of minimal projections of the summands to classes of
projections `q i` of `B`, and `α [1]` to the class of a projection `P` of `B`. By cancellation `P`
is equivalent to the diagonal projection in which `q i` is repeated once for each diagonal entry of
the `i`-th summand. The entries of a partial isometry implementing this equivalence assemble to
matrix units in `B` with the required classes.

These statements concern the Grothendieck group `K₀ᵖ(B) = TauCeti.ProjectionKZero B` of the
projection monoid, which is `K₀(B)` when `B` is unital; the first existence statement needs no unit
in `B`. For the group `K₀(B) = ker (K₀(B⁺) → K₀(ℂ))` of `TauCeti.UnitizationKZero ℂ B`, existence in
terms of scales and uniqueness hold when the unitization `B⁺` has cancellation, with the unitaries
taken in `B⁺`.

## Main statements

* `TauCeti.ProjectionKZero.exists_map_eq_iff` and
  `TauCeti.ProjectionKZero.exists_map_eq_iff_mapsTo_scale`: existence.
* `TauCeti.ProjectionKZero.exists_starAlgHom_map_eq_iff`: existence of a unital lift.
* `TauCeti.ProjectionKZero.map_eq_map_iff_exists_mem_unitary`: uniqueness up to a unitary.
* `TauCeti.UnitizationKZero.exists_map_eq_iff_mapsTo_scale` and
  `TauCeti.UnitizationKZero.map_eq_map_iff_exists_mem_unitary`: existence and uniqueness for
  `K₀` of a possibly nonunital `B`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Chapter 7.
* M. Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C⋆-Algebras. Entropy in
  Operator Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer (2002), Section 1.3.
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Chapter 7.
-/

public section

open Matrix Algebra

namespace TauCeti

variable {ι : Type*} {n : ι → Type*} [∀ i, Fintype (n i)]

namespace ProjectionKZero

private theorem eq_single {B : Type*} [Zero B] (Q : Matrix (Fin 1) (Fin 1) B) :
    Q = Matrix.single 0 0 (Q 0 0) :=
  Matrix.ext fun a b ↦ by
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b, Matrix.single_apply_same]

section Existence

variable {B : Type*} [NonUnitalSemiring B] [StarRing B]

/-- If the class of a projection of `B` is the sum of the classes of projections `q i` of `B`, each
repeated once for every element of `n i`, then `B` contains partial isometries `w a`, one for each
summand, with final projections the `q i` and orthogonal initial projections. -/
private theorem exists_mul_star_eq_of_mem_scale [Fintype ι] (h : HasProjectionCancellation B)
    {q : ι → B} (hq : ∀ i, IsStarProjection (q i))
    (hs : ∑ a : Σ i, n i, GrothendieckAddGroup.of (ProjectionMonoid.mk
      (Matrix.single (0 : Fin 1) (0 : Fin 1) (q a.1)) (isStarProjection_single_iff.2 (hq a.1))) ∈
        scale B) :
    ∃ w : (Σ i, n i) → B, (∀ a, w a * star (w a) = q a.1) ∧
      (∀ a b, a ≠ b → w a * star (w b) = 0) ∧ ∀ a, q a.1 * w a = w a := by
  classical
  obtain ⟨P, hP, hPs⟩ := mem_scale_iff.1 hs
  rw [← map_sum, ← ProjectionMonoid.mk_diagonal (fun a : Σ i, n i ↦ hq a.1),
    of_mk_eq_of_mk_iff_of_hasProjectionCancellation h] at hPs
  obtain ⟨v, -, hvq, hv⟩ := hPs.exists_mul_conjTranspose_mul_self_eq
  have hvv (a b : Σ i, n i) :
      v a 0 * star (v b 0) = diagonal (fun a : Σ i, n i ↦ q a.1) a b := by
    rw [← hvq]
    simp [Matrix.mul_apply]
  refine ⟨fun a ↦ v a 0, fun a ↦ by rw [hvv, diagonal_apply_eq],
    fun a b hab ↦ by rw [hvv, diagonal_apply_ne _ hab], fun a ↦ ?_⟩
  have hva := congr_fun₂ hv a 0
  rwa [hvq, diagonal_mul] at hva

variable [Module ℂ B] [IsScalarTower ℂ B B] [StarModule ℂ B] [Finite ι]

/-- **Existence.** Let `B` have projection cancellation. A homomorphism
`K₀(∀ i, CStarMatrix (n i) (n i) ℂ) → K₀ᵖ(B)` is induced by a `⋆`-homomorphism, not necessarily
unital, exactly when it maps the scale into the scale. -/
theorem exists_map_eq_iff_mapsTo_scale (h : HasProjectionCancellation B)
    {α : ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ) →+ ProjectionKZero B} :
    (∃ φ : (∀ i, CStarMatrix (n i) (n i) ℂ) →⋆ₙₐ[ℂ] B, map (NonUnitalStarRingHom.ofClass φ) = α) ↔
      Set.MapsTo α (scale _) (scale B) := by
  refine ⟨?_, fun hα ↦ ?_⟩
  · rintro ⟨φ, rfl⟩ x hx
    exact map_mem_scale _ hx
  classical
  cases nonempty_fintype ι
  -- `α` sends the minimal projections of the `i`-th summand to the class of a projection `q i`.
  have hq (i : ι) : ∃ (q : B) (hq : IsStarProjection q), ∀ a : n i,
      α (GrothendieckAddGroup.of (ProjectionMonoid.mk _
        (isStarProjection_single_piSingle_single i a))) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk (Matrix.single (0 : Fin 1) (0 : Fin 1) q)
        (isStarProjection_single_iff.2 hq)) := by
    rcases isEmpty_or_nonempty (n i) with _ | ⟨⟨a⟩⟩
    · exact ⟨0, .zero _, fun a ↦ isEmptyElim a⟩
    · obtain ⟨Q, hQ, hQα⟩ := mem_scale_iff.1 (hα (of_mk_mem_scale
        (isStarProjection_single_piSingle_single i a)))
      obtain ⟨q, rfl⟩ : ∃ q, Q = Matrix.single 0 0 q := ⟨_, eq_single Q⟩
      exact ⟨q, isStarProjection_single_iff.1 hQ, fun b ↦ by
        rw [ProjectionMonoid.mk_single_piSingle_single_eq i b a, hQα]⟩
  choose q hq hαq using hq
  have hs := hα (orderUnit_mem_scale _)
  simp_rw [orderUnit_eq_sum_of_mk_single, map_sum, hαq] at hs
  obtain ⟨w, hw, hne, hqw⟩ := exists_mul_star_eq_of_mem_scale h hq hs
  -- The matrix units `star (w a) * w b` define the lift.
  let φ := ((isPiStarMatrixUnits_star_mul hw hne hqw).lift ℂ).comp
    (NonUnitalStarAlgHom.ofClass (StarAlgEquiv.piCongrRight fun i ↦
      (CStarMatrix.ofMatrixStarAlgEquiv (n := n i) (A := ℂ)).symm))
  have hφ (i : ι) (a : n i) : φ (Pi.single i (CStarMatrix.ofMatrix (Matrix.single a a 1))) =
      star (w ⟨i, a⟩) * w ⟨i, a⟩ := by
    simp only [φ, NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass,
      StarAlgEquiv.piCongrRight_single, CStarMatrix.ofMatrixStarAlgEquiv_symm_apply,
      Equiv.symm_apply_apply, IsPiStarMatrixUnits.lift_single, one_smul]
  refine ⟨φ, cstarMatrixPi_addMonoidHom_ext fun i a ↦ ?_⟩
  rw [hαq, map_of_mk, of_mk_eq_of_mk_iff_of_hasProjectionCancellation h,
    Matrix.map_single _ _ _ (NonUnitalStarRingHom.ofClass φ), NonUnitalStarRingHom.coe_ofClass,
    hφ, isMurrayVonNeumannEquivalent_single_iff]
  exact ⟨w ⟨i, a⟩, isStarPartialIsometry_iff.2 (by rw [hw, hqw]), rfl, hw _⟩

/-- **Existence, for positive maps.** Let `B` have projection cancellation. A homomorphism
`K₀(∀ i, CStarMatrix (n i) (n i) ℂ) → K₀ᵖ(B)` is induced by a `⋆`-homomorphism, not necessarily
unital, exactly when it is positive and maps the class `[1]` of the unit into the scale. -/
theorem exists_map_eq_iff [∀ i, DecidableEq (n i)] (h : HasProjectionCancellation B)
    {α : ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ) →+ ProjectionKZero B} :
    (∃ φ : (∀ i, CStarMatrix (n i) (n i) ℂ) →⋆ₙₐ[ℂ] B, map (NonUnitalStarRingHom.ofClass φ) = α) ↔
      (∀ x ∈ positiveCone _, α x ∈ positiveCone B) ∧ α (orderUnit _) ∈ scale B := by
  refine ⟨?_, fun ⟨hpos, h1⟩ ↦ (exists_map_eq_iff_mapsTo_scale h).2 fun x hx ↦ ?_⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨fun x hx ↦ map_mem_positiveCone _ hx, map_mem_scale _ (orderUnit_mem_scale _)⟩
  · refine mem_scale_of_add_mem_scale h (hpos _ (scale_subset_positiveCone hx))
      (hpos _ (sub_mem_positiveCone_of_mem_scale hx)) ?_
    rwa [← map_add, add_sub_cancel]

end Existence

section Projection

variable {A B : Type*} [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]

/-- Under cancellation, if two star homomorphisms send the class of a projection `p` to the same
class, then the images of `p` are equivalent. -/
private theorem exists_star_mul_eq_of_map_eq (h : HasProjectionCancellation B) {f g : A →⋆ₙ+* B}
    {p : A} (hp : IsStarProjection (Matrix.single (0 : Fin 1) (0 : Fin 1) p))
    (hfg : map f (GrothendieckAddGroup.of (ProjectionMonoid.mk _ hp)) =
      map g (GrothendieckAddGroup.of (ProjectionMonoid.mk _ hp))) :
    ∃ v : B, star v * v = f p ∧ v * star v = g p := by
  rw [map_of_mk, map_of_mk, of_mk_eq_of_mk_iff_of_hasProjectionCancellation h, Matrix.map_single,
    Matrix.map_single, isMurrayVonNeumannEquivalent_single_iff] at hfg
  obtain ⟨v, -, hv⟩ := hfg
  exact ⟨v, hv⟩

end Projection

section Unital

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [Finite ι]

/-- **Existence of unital lifts.** Let `B` be unital with projection cancellation. A homomorphism
`K₀(∀ i, CStarMatrix (n i) (n i) ℂ) → K₀(B)` is induced by a unital `⋆`-homomorphism exactly when
it is positive and maps the class `[1]` to `[1]`. -/
theorem exists_starAlgHom_map_eq_iff [∀ i, DecidableEq (n i)] [StarModule ℂ B]
    (h : HasProjectionCancellation B)
    {α : ProjectionKZero (∀ i, CStarMatrix (n i) (n i) ℂ) →+ ProjectionKZero B} :
    (∃ φ : (∀ i, CStarMatrix (n i) (n i) ℂ) →⋆ₐ[ℂ] B, map (NonUnitalStarRingHom.ofClass φ) = α) ↔
      (∀ x ∈ positiveCone _, α x ∈ positiveCone B) ∧ α (orderUnit _) = orderUnit B := by
  refine ⟨?_, fun ⟨hpos, h1⟩ ↦ ?_⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨fun x hx ↦ map_mem_positiveCone _ hx, map_orderUnit _ (map_one φ)⟩
  · obtain ⟨φ, rfl⟩ := (exists_map_eq_iff h).2 ⟨hpos, h1 ▸ orderUnit_mem_scale B⟩
    have hφ : φ 1 = 1 := (map_orderUnit_eq_orderUnit_iff h _).1 h1
    exact ⟨{ φ with
      map_one' := hφ
      commutes' := fun c ↦ by
        simp [Algebra.algebraMap_eq_smul_one, hφ] }, rfl⟩

omit [Algebra ℂ B] in
/-- If `f` and `g` send `[1]` to the same class, then `1 - f 1` and `1 - g 1` are equivalent. -/
private theorem exists_star_mul_eq_one_sub (h : HasProjectionCancellation B) {A : Type*}
    [Semiring A] [StarRing A] {f g : A →⋆ₙ+* B} (hfg : map f (orderUnit A) = map g (orderUnit A)) :
    ∃ w : B, star w * w = 1 - f 1 ∧ w * star w = 1 - g 1 := by
  have hp (f : A →⋆ₙ+* B) : IsStarProjection ((1 : Matrix (Fin 1) (Fin 1) A).map f) :=
    (IsStarProjection.one _).matrix_map f
  have hs (f : A →⋆ₙ+* B) : 1 - (1 : Matrix (Fin 1) (Fin 1) A).map f =
      Matrix.single 0 0 (1 - f 1) := by
    rw [eq_single (1 - _), Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply_eq,
      Matrix.one_apply_eq]
  -- `[1 - f 1] = [1] - f [1]`.
  have h1 (f : A →⋆ₙ+* B) : GrothendieckAddGroup.of (ProjectionMonoid.mk _ (hp f).one_sub) =
      orderUnit B - map f (orderUnit A) := by
    rw [orderUnit_def, orderUnit_def, map_of_mk, ← ProjectionMonoid.mk_add_mk_one_sub (hp f),
      map_add, add_sub_cancel_left]
  have hw := (of_mk_eq_of_mk_iff_of_hasProjectionCancellation h (hp f).one_sub (hp g).one_sub).1
    (by rw [h1, h1, hfg])
  rw [hs, hs, isMurrayVonNeumannEquivalent_single_iff] at hw
  obtain ⟨w, -, hw⟩ := hw
  exact ⟨w, hw⟩

/-- **Uniqueness.** Let `B` be unital with projection cancellation. Two `⋆`-homomorphisms
`(∀ i, CStarMatrix (n i) (n i) ℂ) → B`, not necessarily unital, induce the same map on `K₀` exactly
when they are conjugate by a unitary of `B`. -/
theorem map_eq_map_iff_exists_mem_unitary (h : HasProjectionCancellation B)
    {φ ψ : (∀ i, CStarMatrix (n i) (n i) ℂ) →⋆ₙₐ[ℂ] B} :
    map (NonUnitalStarRingHom.ofClass φ) = map (NonUnitalStarRingHom.ofClass ψ) ↔
      ∃ u ∈ unitary B, ∀ x, u * φ x * star u = ψ x := by
  classical
  constructor
  · intro hφψ
    have hv (i : ι) (a : n i) := exists_star_mul_eq_of_map_eq h
      (isStarProjection_single_piSingle_single i a) (DFunLike.congr_fun hφψ _)
    have hw := DFunLike.congr_fun hφψ (orderUnit _)
    obtain ⟨w, hwφ, hwψ⟩ := exists_star_mul_eq_one_sub h hw
    let e := StarAlgEquiv.piCongrRight fun i ↦
      CStarMatrix.ofMatrixStarAlgEquiv (n := n i) (A := ℂ)
    obtain ⟨u, hu, huφ⟩ := NonUnitalStarAlgHom.exists_mem_unitary_mul_map_pi_mul_star_eq
      (φ.comp (NonUnitalStarAlgHom.ofClass e))
      (ψ.comp (NonUnitalStarAlgHom.ofClass e)) (w := w)
      (fun i ⟨a⟩ ↦ ⟨a, by simpa [e, StarAlgEquiv.piCongrRight_single,
        CStarMatrix.ofMatrixStarAlgEquiv_apply] using hv i a⟩)
      (by simpa using hwφ) (by simpa using hwψ)
    exact ⟨u, hu, fun x ↦ by simpa using huφ (e.symm x)⟩
  · rintro ⟨u, hu, huφ⟩
    exact map_eq_map_of_mem_unitary hu huφ

end Unital

end ProjectionKZero

namespace UnitizationKZero

variable {B : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [StarModule ℂ B]

/-- If the scale generates `K₀ᵖ(A)` and `B⁺` has cancellation, then a homomorphism `K₀(A) → K₀(B)`
mapping the scale into the scale restricts to a homomorphism `K₀ᵖ(A) → K₀ᵖ(B)` with the same
property. -/
private theorem exists_ofProjectionKZero_eq {A : Type*} [NonUnitalSemiring A] [StarRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    (hA : AddSubgroup.closure (ProjectionKZero.scale A) = ⊤)
    (h : HasProjectionCancellation (Unitization ℂ B))
    {α : UnitizationKZero ℂ A →+ UnitizationKZero ℂ B}
    (hα : Set.MapsTo α (scale ℂ A) (scale ℂ B)) :
    ∃ β : ProjectionKZero A →+ ProjectionKZero B,
      Set.MapsTo β (ProjectionKZero.scale A) (ProjectionKZero.scale B) ∧
        ∀ x, ofProjectionKZero ℂ B (β x) = α (ofProjectionKZero ℂ A x) := by
  have hinj := ofProjectionKZero_injective ℂ h
  have hle : ⊤ ≤ (ofProjectionKZero ℂ B).range.comap (α.comp (ofProjectionKZero ℂ A)) := by
    rw [← hA, AddSubgroup.closure_le]
    intro x hx
    obtain ⟨y, -, hy⟩ := mem_scale_iff.1 (hα (ofProjectionKZero_mem_scale hx))
    exact ⟨y, hy⟩
  let β := (AddMonoidHom.ofInjective hinj).symm.toAddMonoidHom.comp
    ((α.comp (ofProjectionKZero ℂ A)).codRestrict _ fun x ↦ hle (AddSubgroup.mem_top x))
  have hβ (x : ProjectionKZero A) :
      ofProjectionKZero ℂ B (β x) = α (ofProjectionKZero ℂ A x) :=
    congrArg Subtype.val ((AddMonoidHom.ofInjective hinj).apply_symm_apply _)
  refine ⟨β, fun x hx ↦ ?_, hβ⟩
  obtain ⟨y, hy, hyx⟩ := mem_scale_iff.1 (hα (ofProjectionKZero_mem_scale hx))
  rwa [← hinj (hyx.trans (hβ x).symm)]

variable [Finite ι]

/-- **Existence, for possibly nonunital targets.** Let the unitization of `B` have projection
cancellation. A homomorphism `K₀(∀ i, CStarMatrix (n i) (n i) ℂ) → K₀(B)` is induced by a
`⋆`-homomorphism exactly when it maps the scale into the scale. -/
theorem exists_map_eq_iff_mapsTo_scale (h : HasProjectionCancellation (Unitization ℂ B))
    {α : UnitizationKZero ℂ (∀ i, CStarMatrix (n i) (n i) ℂ) →+ UnitizationKZero ℂ B} :
    (∃ φ : (∀ i, CStarMatrix (n i) (n i) ℂ) →⋆ₙₐ[ℂ] B, map φ = α) ↔
      Set.MapsTo α (scale ℂ _) (scale ℂ B) := by
  classical
  refine ⟨?_, fun hα ↦ ?_⟩
  · rintro ⟨φ, rfl⟩ x hx
    exact map_mem_scale φ hx
  obtain ⟨β, hβs, hβ⟩ :=
    exists_ofProjectionKZero_eq ProjectionKZero.closure_scale_cstarMatrixPi h hα
  obtain ⟨φ, rfl⟩ := (ProjectionKZero.exists_map_eq_iff_mapsTo_scale (.of_unitization ℂ h)).2 hβs
  refine ⟨φ, DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [← ofProjectionKZero_unitalEquiv x, map_ofProjectionKZero, hβ]

/-- **Uniqueness, for possibly nonunital targets.** Let the unitization `B⁺` of `B` have projection
cancellation. Two `⋆`-homomorphisms `(∀ i, CStarMatrix (n i) (n i) ℂ) → B` induce the same map on
`K₀` exactly when they are conjugate by a unitary of `B⁺`. -/
theorem map_eq_map_iff_exists_mem_unitary (h : HasProjectionCancellation (Unitization ℂ B))
    {φ ψ : (∀ i, CStarMatrix (n i) (n i) ℂ) →⋆ₙₐ[ℂ] B} :
    map φ = map ψ ↔ ∃ u ∈ unitary (Unitization ℂ B), ∀ x, u * φ x * star u = ψ x := by
  classical
  exact map_eq_map_iff.trans (ProjectionKZero.map_eq_map_iff_exists_mem_unitary h)

end UnitizationKZero

end TauCeti
