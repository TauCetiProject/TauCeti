/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.WeightSpace
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Limits of points along a cocharacter

Let the affine monoid scheme `G = Spec H`, for example an affine group, act on `Spec A` from the
right, by a comodule algebra structure on `A`. Let `λ : 𝔾ₘ → G` be a cocharacter. A point `q` of
`Spec A` is the **limit of the point `p` along `λ`** if the morphism `t ↦ p · λ(t)` from `𝔾ₘ` to
`Spec A` extends to the affine line, with the value `q` at `t = 0`.

The action is a right action, so for the action `p · g = g⁻¹ p g` of `G` on itself by conjugation
the translate of `p` by `λ(t)` is `λ(t)⁻¹ p λ(t)`. The dynamic parabolic subgroup `P(λ)` asks for
the limit of `λ(t) p λ(t)⁻¹`. This is the limit of `p` along the opposite cocharacter `λ⁻¹`.

Let `λ` be a cocharacter of a diagonalizable group `D(X) → G`. The weights `χ` such that the
`χ`-component of some function does not vanish at `p` decide whether the limit exists: it exists if
and only if `λ` pairs nonnegatively with each of these weights.

## Main definitions

* `BialgHom.IsCocharacterLimit`: the point `q` is the limit of `p` along `λ`.

## Main results

* `BialgHom.IsCocharacterLimit.unique`: the limit is unique.
* `BialgHom.IsCocharacterLimit.algHom_comp` and `BialgHom.IsCocharacterLimit.comp_algHom`: limits
  are natural in the algebra of values and in the scheme on which `G` acts.
* `BialgHom.isCocharacterLimit_corestrict_iff`: limits for the action through a homomorphism.
* `BialgHom.IsCocharacterLimit.pointAct_pointsHom_eq`: the values of `λ` fix each limit along `λ`.
* `BialgHom.IsCocharacterLimit.pointAct`: if `p` has the limit `q` along `λ` and `g` is in
  `P(λ⁻¹)`, then the limit of `p · g` is the translate of `q` by the limit of `g`.
* `BialgHom.IsCocharacterLimit.eq_of_oppositeCocharacter`: if a point has limits along `λ` and
  along `λ⁻¹`, then it is equal to its limit along `λ`.
* `BialgHom.isCocharacterLimit_conjCocharacter_iff`: limits along a conjugate cocharacter.
* `BialgHom.IsCocharacterLimit.ker_orbitAlgHom_le`: the limit of a rational point lies in the
  closure of its orbit.
* `BialgHom.exists_isCocharacterLimit_cocharacter_iff`: the existence of a limit, in terms of
  weights.
* `BialgHom.exists_isCocharacterLimit_cocharacter`: the existence of a limit in a given
  closed subscheme, in terms of weights.

## References

* G. R. Kempf, *Instability in invariant theory*, Annals of Mathematics 108 (1978), 299–316.
* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 2, §1.
-/

public section

open Polynomial TauCeti TauCeti.Cocharacter TauCeti.ComoduleAlgebra WithConv
open scoped TensorProduct

namespace BialgHom

section Limit

variable {R H A S : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R H A] [CommSemiring S] [Algebra R S] {l : H →ₐc[R] LaurentPolynomial R}
  {p q q' : A →ₐ[R] S}

/-- The point `q` of `Spec A` is the **limit of the point `p` along the cocharacter `λ`**: the
translates `p · λ(t)` extend over `t = 0`, and `q` is the value there. -/
def IsCocharacterLimit (l : H →ₐc[R] LaurentPolynomial R) (p q : A →ₐ[R] S) : Prop :=
  ∃ F : A →ₐ[R] S[X],
    (toLaurentAlg.restrictScalars R).comp F =
        ((IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp p).pointAct (genericPoint S l) ∧
      ((aeval (0 : S)).restrictScalars R).comp F = q

theorem isCocharacterLimit_iff :
    IsCocharacterLimit l p q ↔ ∃ F : A →ₐ[R] S[X],
      (toLaurentAlg.restrictScalars R).comp F =
          ((IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp p).pointAct (genericPoint S l) ∧
        ((aeval (0 : S)).restrictScalars R).comp F = q :=
  Iff.rfl

/-- The limit along a cocharacter is unique. -/
theorem IsCocharacterLimit.unique (h : IsCocharacterLimit l p q) (h' : IsCocharacterLimit l p q') :
    q = q' := by
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨F', hF', rfl⟩ := h'
  congr 1
  ext1 a
  exact toLaurent_injective (DFunLike.congr_fun (hF.trans hF'.symm) a)

/-- The translate of the constant family of `p` by the constant point of `g` is the constant family
of `p · g`. -/
theorem _root_.AlgHom.pointAct_constPoint (p : A →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    ((IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp p).pointAct (constPoint S g) =
      (IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp (p.pointAct g) := by
  rw [AlgHom.comp_pointAct, constPoint_apply, AlgHom.mapValue_apply]

/-- The value at `T = u` of the family `p · λ(T)` is `p · λ(u)`. -/
theorem laurentEval_comp_pointAct_genericPoint (l : H →ₐc[R] LaurentPolynomial R) (p : A →ₐ[R] S)
    (u : Sˣ) :
    ((laurentEval (R := S) u).restrictScalars R).comp
        (((IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp p).pointAct (genericPoint S l)) =
      p.pointAct (pointsHom S l u) := by
  rw [AlgHom.comp_pointAct, mapValue_laurentEval_genericPoint]
  congr 1
  ext
  simp

/-- Let the map `ψ` of polynomial algebras extend to the map `ψ'` of Laurent polynomial algebras,
which is `φ` on constants. If `F` extends the family `p · λ(T)` over `T = 0`, then `ψ ∘ F` extends
its image under `ψ'`. -/
private theorem toLaurentAlg_comp_comp_eq {T : Type*} [CommSemiring T] [Algebra R T]
    {φ : S →ₐ[R] T} {ψ : S[X] →ₐ[R] T[X]} {ψ' : LaurentPolynomial S →ₐ[R] LaurentPolynomial T}
    (hψ : (toLaurentAlg.restrictScalars R).comp ψ = ψ'.comp (toLaurentAlg.restrictScalars R))
    (hφ : ψ'.comp (IsScalarTower.toAlgHom R S (LaurentPolynomial S)) =
      (IsScalarTower.toAlgHom R T (LaurentPolynomial T)).comp φ) {F : A →ₐ[R] S[X]}
    (hF : (toLaurentAlg.restrictScalars R).comp F =
      ((IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp p).pointAct (genericPoint S l)) :
    (toLaurentAlg.restrictScalars R).comp (ψ.comp F) =
      ((IsScalarTower.toAlgHom R T (LaurentPolynomial T)).comp (φ.comp p)).pointAct
        (AlgHom.mapValue ψ' (genericPoint S l)) := by
  rw [← AlgHom.comp_assoc, hψ, AlgHom.comp_assoc, hF, AlgHom.comp_pointAct, ← AlgHom.comp_assoc,
    hφ, AlgHom.comp_assoc]

/-- Limits along a cocharacter are natural in the algebra of values. -/
theorem IsCocharacterLimit.algHom_comp {T : Type*} [CommSemiring T] [Algebra R T] (φ : S →ₐ[R] T)
    (h : IsCocharacterLimit l p q) : IsCocharacterLimit l (φ.comp p) (φ.comp q) := by
  obtain ⟨F, hF, rfl⟩ := isCocharacterLimit_iff.mp h
  refine isCocharacterLimit_iff.mpr ⟨(Polynomial.mapAlgHom φ).comp F, ?_, ?_⟩
  · rw [← mapValue_genericPoint φ]
    exact toLaurentAlg_comp_comp_eq (by ext a <;> simp) (by ext a : 1; simp) hF
  · ext a; simp

/-- An equivariant algebra map `φ : B → A` induces a map from the points of `A` to those of `B` that
preserves limits along cocharacters. -/
theorem IsCocharacterLimit.comp_algHom {B : Type*} [Semiring B] [Algebra R B]
    [ComoduleAlgebra R H B] (h : IsCocharacterLimit l p q) {φ : B →ₐ[R] A}
    (hφ : ∀ b : B, Comodule.coact (R := R) (C := H) (φ b) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) b)) :
    IsCocharacterLimit l (p.comp φ) (q.comp φ) := by
  obtain ⟨F, hF, rfl⟩ := isCocharacterLimit_iff.mp h
  refine isCocharacterLimit_iff.mpr ⟨F.comp φ, ?_, (AlgHom.comp_assoc _ _ _).symm⟩
  rw [← AlgHom.comp_assoc, hF, ← AlgHom.comp_assoc, AlgHom.pointAct_comp _ _ hφ]

/-- **Limits and restriction of the action.** Let a second monoid scheme `Spec K` act through a
homomorphism to `Spec H`, given by `f : H → K`. The limits along a cocharacter of `Spec K` are the
limits along its image in `Spec H`. -/
theorem isCocharacterLimit_corestrict_iff {K : Type*} [Semiring K] [Bialgebra R K]
    (f : H →ₐc[R] K) (l : K →ₐc[R] LaurentPolynomial R) :
    (letI := Corestrict (A := A) f
     IsCocharacterLimit l p q) ↔ IsCocharacterLimit (l.comp f) p q := by
  let := Corestrict (A := A) f
  rw [isCocharacterLimit_iff, isCocharacterLimit_iff, pointAct_corestrict,
    genericPoint_eq_pointsHom, genericPoint_eq_pointsHom, pointsHom_comp]

/-- The translates of `p` by the values of `λ` have the same limit along `λ` as `p`. -/
theorem IsCocharacterLimit.pointAct_pointsHom (h : IsCocharacterLimit l p q) (u : Sˣ) :
    IsCocharacterLimit l (p.pointAct (pointsHom S l u)) q := by
  obtain ⟨F, hF, rfl⟩ := isCocharacterLimit_iff.mp h
  let ρ : S[X] →ₐ[R] S[X] := (aeval (C (u : S) * X)).restrictScalars R
  refine isCocharacterLimit_iff.mpr ⟨ρ.comp F, ?_, ?_⟩
  · rw [← AlgHom.pointAct_constPoint, ← AlgHom.pointAct_mul, ← mapValue_rescale_genericPoint]
    exact toLaurentAlg_comp_comp_eq (φ := .id R S) (by ext a <;> simp [ρ]) (by ext a : 1; simp) hF
  · rw [← AlgHom.comp_assoc]
    congr 1
    ext <;> simp [ρ]

/-- Let `q` be the limit of `p` along `λ`, and let the polynomial point `E` extend the family
`λ(T)⁻¹ g λ(T)` over `T = 0`. Then the limit of `p · g` is the translate of `q` by the value of `E`
at `T = 0`. -/
private theorem IsCocharacterLimit.pointAct_evalZeroPoint (h : IsCocharacterLimit l p q)
    {g : WithConv (H →ₐ[R] S)} {E : WithConv (H →ₐ[R] S[X])}
    (hE : genericPoint S l * ofPolyPoint S E = constPoint S g * genericPoint S l) :
    IsCocharacterLimit l (p.pointAct g) (q.pointAct (evalZeroPoint S E)) := by
  obtain ⟨F, hF, rfl⟩ := isCocharacterLimit_iff.mp h
  refine isCocharacterLimit_iff.mpr ⟨F.pointAct E, ?_, ?_⟩
  · rw [AlgHom.comp_pointAct, hF, ← ofPolyPoint_def, ← AlgHom.pointAct_mul, hE,
      AlgHom.pointAct_mul, AlgHom.pointAct_constPoint]
  · rw [AlgHom.comp_pointAct, ← evalZeroPoint_def]

/-- The limit of `p` along `λ` is fixed by the values of `λ`. -/
theorem IsCocharacterLimit.pointAct_pointsHom_eq (h : IsCocharacterLimit l p q) (u : Sˣ) :
    q.pointAct (pointsHom S l u) = q := by
  refine IsCocharacterLimit.unique ?_ (h.pointAct_pointsHom u)
  simpa only [evalZeroPoint_constPolyPoint] using
    h.pointAct_evalZeroPoint (E := constPolyPoint S (pointsHom S l u)) <| by
      rw [ofPolyPoint_constPolyPoint, (constPoint_pointsHom_commute_genericPoint l u).eq]

/-- The limit of `p` along `λ` is fixed by `λ`. -/
theorem IsCocharacterLimit.pointAct_genericPoint_eq (h : IsCocharacterLimit l p q) :
    ((IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp q).pointAct (genericPoint S l) =
      (IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp q := by
  rw [genericPoint_eq_pointsHom]
  exact (h.algHom_comp _).pointAct_pointsHom_eq _

/-- The point `q` is its own limit along `λ` exactly when `λ` fixes `q`. -/
theorem isCocharacterLimit_self_iff :
    IsCocharacterLimit l q q ↔
      ((IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp q).pointAct (genericPoint S l) =
        (IsScalarTower.toAlgHom R S (LaurentPolynomial S)).comp q := by
  refine ⟨fun h ↦ h.pointAct_genericPoint_eq, fun h ↦ isCocharacterLimit_iff.mpr
    ⟨(IsScalarTower.toAlgHom R S S[X]).comp q, ?_, ?_⟩⟩
  · rw [h]
    ext a; simp
  · ext a; simp

/-- A limit along `λ` is its own limit along `λ`. -/
theorem IsCocharacterLimit.self (h : IsCocharacterLimit l p q) : IsCocharacterLimit l q q :=
  isCocharacterLimit_self_iff.mpr h.pointAct_genericPoint_eq

end Limit

section Closure

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H] [Semiring A]
  [Algebra R A] [ComoduleAlgebra R H A] {l : H →ₐc[R] LaurentPolynomial R}

/-- **The limit of a rational point lies in the closure of its orbit**: a function that vanishes on
the orbit of `x` vanishes at each limit of `x` along a cocharacter. -/
theorem IsCocharacterLimit.ker_orbitAlgHom_le {x y : A →ₐ[R] R} (h : IsCocharacterLimit l x y) :
    RingHom.ker (orbitAlgHom H x : A →+* H) ≤ RingHom.ker (y : A →+* R) := by
  obtain ⟨F, hF, rfl⟩ := h
  intro a ha
  have ha' : orbitAlgHom H x a = 0 := by simpa using ha
  -- Both `IsScalarTower.toAlgHom` and `Algebra.ofId` are the algebra map from `R`, which is unique.
  have h : (toLaurentAlg.restrictScalars R).comp F =
      (genericPoint R l).ofConv.comp (orbitAlgHom H x) := by
    rw [hF, comp_orbitAlgHom, toConv_ofConv, Subsingleton.elim
      (IsScalarTower.toAlgHom R R (LaurentPolynomial R)) (Algebra.ofId R (LaurentPolynomial R))]
  have h0 : F a = 0 := toLaurent_injective <| by
    simpa [ha'] using DFunLike.congr_fun h a
  simp [RingHom.mem_ker, h0]

end Closure

section Opposite

variable {R H A S : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R H A] [CommSemiring S] [Algebra R S] {l : H →ₐc[R] LaurentPolynomial R}
  {p q r : A →ₐ[R] S}

/-- `λ` fixes `q` exactly when `λ⁻¹` does. -/
@[simp]
theorem isCocharacterLimit_oppositeCocharacter_self_iff :
    IsCocharacterLimit l.oppositeCocharacter q q ↔ IsCocharacterLimit l q q := by
  suffices h : ∀ l : H →ₐc[R] LaurentPolynomial R, IsCocharacterLimit l q q →
      IsCocharacterLimit l.oppositeCocharacter q q from
    ⟨fun hq ↦ l.oppositeCocharacter_oppositeCocharacter ▸ h _ hq, h l⟩
  intro l hq
  have hq := hq.pointAct_genericPoint_eq
  rw [isCocharacterLimit_self_iff]
  conv_lhs => rw [← hq, ← AlgHom.pointAct_mul, genericPoint_mul_genericPoint_oppositeCocharacter,
    AlgHom.pointAct_one]

/-- If `p` has the limit `q` along `λ`, and also has some limit along `λ⁻¹`, then `p = q`. -/
theorem IsCocharacterLimit.eq_of_oppositeCocharacter (h : IsCocharacterLimit l p q)
    (h' : IsCocharacterLimit l.oppositeCocharacter p r) : p = q := by
  obtain ⟨F, hF, rfl⟩ := isCocharacterLimit_iff.mp h
  obtain ⟨F', hF', -⟩ := isCocharacterLimit_iff.mp h'
  let i : LaurentPolynomial S →ₐ[R] LaurentPolynomial S :=
    LaurentPolynomial.invert.toAlgHom.restrictScalars R
  -- The translates of `p` by `λ⁻¹(t)` are those by `λ(t)`, with `t` replaced by `t⁻¹`.
  have hi : i.comp ((toLaurentAlg.restrictScalars R).comp F) =
      (toLaurentAlg.restrictScalars R).comp F' := by
    rw [hF, hF', AlgHom.comp_pointAct, mapValue_invert_genericPoint, ← AlgHom.comp_assoc]
    congr 2
    ext a : 1
    simp [i]
  have h1 : ((laurentEval (R := S) 1).restrictScalars R).comp
      ((toLaurentAlg.restrictScalars R).comp F) = p := by
    rw [hF, laurentEval_comp_pointAct_genericPoint, map_one, AlgHom.pointAct_one]
  ext a
  obtain ⟨c, -, hc⟩ := LaurentPolynomial.exists_eq_C_of_toLaurent_eq_invert (F' a) (F a) <| by
    simpa [i] using (DFunLike.congr_fun hi a).symm
  rw [← DFunLike.congr_fun h1 a]
  simp [hc]

end Opposite

section Parabolic

variable {R H A S : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring A]
  [Algebra R A] [ComoduleAlgebra R H A] [CommSemiring S] [Algebra R S]
  {l : H →ₐc[R] LaurentPolynomial R} {p q : A →ₐ[R] S}

/-- **Limits and the dynamic parabolic subgroup.** If `q` is the limit of `p` along `λ`, and `g` is
in `P(λ⁻¹)`, so that `λ(t)⁻¹ g λ(t)` has a limit `g₀`, then `q · g₀` is the limit of `p · g`. -/
theorem IsCocharacterLimit.pointAct (h : IsCocharacterLimit l p q)
    (g : parabolic S l.oppositeCocharacter) :
    IsCocharacterLimit l (p.pointAct g.val) (q.pointAct (limit S l.oppositeCocharacter g)) := by
  rw [limit_apply]
  refine h.pointAct_evalZeroPoint ?_
  rw [ofPolyPoint_extend, conjugate_apply, genericPoint_oppositeCocharacter, inv_inv, mul_assoc,
    mul_inv_cancel_left]

/-- Let `q` be the limit of `p` along `λ`, and let `p = q · a v` with `a ∈ P(λ)` and `v ∈ U(λ⁻¹)`.
Then `p · v⁻¹ = q`, so `v⁻¹` moves `p` to its limit. -/
theorem IsCocharacterLimit.pointAct_inv_eq (h : IsCocharacterLimit l p q)
    {a v : WithConv (H →ₐ[R] S)} (ha : a ∈ parabolic S l)
    (hv : v ∈ unipotent S l.oppositeCocharacter) (hp : q.pointAct (a * v) = p) :
    p.pointAct v⁻¹ = q := by
  -- The point `p · v⁻¹ = q · a` has limits along `λ` and along `λ⁻¹`.
  obtain ⟨hv', hv1⟩ := mem_unipotent_iff.mp (inv_mem hv)
  have hpa : p.pointAct v⁻¹ = q.pointAct a := by
    rw [← hp, ← AlgHom.pointAct_mul, mul_inv_cancel_right]
  have h₁ : IsCocharacterLimit l (q.pointAct a) q := by
    simpa only [hv1, AlgHom.pointAct_one, hpa] using h.pointAct ⟨v⁻¹, hv'⟩
  rw [hpa]
  exact h₁.eq_of_oppositeCocharacter <|
    (isCocharacterLimit_oppositeCocharacter_self_iff.mpr h.self).pointAct
      ⟨a, by rwa [l.oppositeCocharacter_oppositeCocharacter]⟩

end Parabolic

section InfiniteUnits

variable {R H A F : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R H A] [CommRing F] [IsDomain F] [Infinite Fˣ] [Algebra R F]
  {l : H →ₐc[R] LaurentPolynomial R} {p q : A →ₐ[R] F}

/-- Over a domain with infinitely many units, for example an infinite field, a function that does
not vanish at the limit of `p` along `λ` does not vanish at some translate `p · λ(t)`. -/
theorem IsCocharacterLimit.exists_pointAct_pointsHom_apply_ne_zero (h : IsCocharacterLimit l p q)
    {a : A} (ha : q a ≠ 0) : ∃ t : Fˣ, p.pointAct (pointsHom F l t) a ≠ 0 := by
  obtain ⟨P, hP, rfl⟩ := isCocharacterLimit_iff.mp h
  by_contra! h0
  -- Each unit is a root of the polynomial `P a`.
  have hroot (t : Fˣ) : (P a).IsRoot t := by
    have ht := h0 t
    rw [← laurentEval_comp_pointAct_genericPoint, ← hP] at ht
    simpa using ht
  have hPa : P a = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
    (Set.infinite_range_of_injective Units.val_injective).mono <| Set.range_subset_iff.mpr hroot
  exact ha (by simp [hPa])

end InfiniteUnits

section Conjugate

variable {R H A S : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [Semiring A]
  [Algebra R A] [ComoduleAlgebra R H A] [CommSemiring S] [Algebra R S]
  {l : H →ₐc[R] LaurentPolynomial R} {p q : A →ₐ[R] S}

/-- If `q` is the limit of `p · g` along `λ`, then `q · g⁻¹` is the limit of `p` along `gλg⁻¹`. -/
theorem IsCocharacterLimit.conjCocharacter {g : WithConv (H →ₐ[R] R)}
    (h : IsCocharacterLimit l (p.pointAct (AlgHom.mapValue (Algebra.ofId R S) g)) q) :
    IsCocharacterLimit (l.conjCocharacter g) p
      (q.pointAct (AlgHom.mapValue (Algebra.ofId R S) g⁻¹)) := by
  obtain ⟨F, hF, rfl⟩ := h
  refine ⟨F.pointAct (AlgHom.mapValue (Algebra.ofId R S[X]) g⁻¹), ?_, ?_⟩
  · simp only [AlgHom.comp_pointAct, hF, BialgHom.genericPoint_conjCocharacter,
      AlgHom.pointAct_mul, AlgHom.mapValue_mapValue_ofId, map_inv]
  · rw [AlgHom.comp_pointAct, AlgHom.mapValue_mapValue_ofId]

/-- **Limits along a conjugate cocharacter.** The point `q` is the limit of `p` along `gλg⁻¹`
exactly when `q · g` is the limit of `p · g` along `λ`. -/
theorem isCocharacterLimit_conjCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    IsCocharacterLimit (l.conjCocharacter g) p q ↔
      IsCocharacterLimit l (p.pointAct (AlgHom.mapValue (Algebra.ofId R S) g))
        (q.pointAct (AlgHom.mapValue (Algebra.ofId R S) g)) := by
  have hg (p : A →ₐ[R] S) : (p.pointAct (AlgHom.mapValue (Algebra.ofId R S) g)).pointAct
      (AlgHom.mapValue (Algebra.ofId R S) g⁻¹) = p := by
    rw [← AlgHom.pointAct_mul, ← map_mul, mul_inv_cancel, map_one, AlgHom.pointAct_one]
  refine ⟨fun h ↦ ?_, fun h ↦ hg q ▸ h.conjCocharacter⟩
  have h' := IsCocharacterLimit.conjCocharacter (g := g⁻¹) ((hg p).symm ▸ h)
  rwa [BialgHom.conjCocharacter_conjCocharacter, inv_mul_cancel, BialgHom.conjCocharacter_one,
    inv_inv] at h'

end Conjugate

section Weights

variable {k H A X S : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [Semiring A] [Algebra k A]
  [ComoduleAlgebra k H A] [CommGroup X] [CommRing S] [Algebra k S] {π : H →ₐc[k] MonoidAlgebra k X}
  {ψ : X →* Multiplicative ℤ}

/-- Let `D(X)` act on `Spec A` through `D(X) → G`, and let `ψ` be a cocharacter of `D(X)`. The
translate by `ψ(t)` multiplies the value of a function of weight `χ` by `t ^ ⟨χ, ψ⟩`. -/
theorem pointAct_genericPoint_cocharacter_apply {χ : X} {a : A}
    (ha : letI := Corestrict (A := A) π; a ∈ Comodule.weightSpace k X A χ) (p : A →ₐ[k] S) :
    ((IsScalarTower.toAlgHom k S (LaurentPolynomial S)).comp p).pointAct
        (genericPoint S (π.cocharacter ψ)) a =
      LaurentPolynomial.C (p a) * LaurentPolynomial.T (ψ χ).toAdd := by
  let := Corestrict (A := A) π
  rw [genericPoint_eq_pointsHom, BialgHom.pointsHom_cocharacter, ← BialgHom.pointAct_corestrict,
    AlgHom.pointAct_apply_of_mem_weightSpace ha, ← LaurentPolynomial.genericUnit_zpow_val]
  have h := congrArg Units.val (DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom
    (R := k) ψ (LaurentPolynomial.genericUnit S) χ)
  rw [DiagonalizableGroup.pairing_def] at h
  simpa using congrArg (LaurentPolynomial.C (p a) * ·) h

variable {x : A →ₐ[k] S}

/-- **Limits and weights.** Let `D(X)` act on `Spec A` through `D(X) → G`, and let `ψ` be a
cocharacter of `D(X)`. Suppose that `ψ` pairs nonnegatively with each weight `χ` such that the
`χ`-component of some function does not vanish at `x`, and positively if this function is in `J`.
Then the limit of `x` along `ψ` exists, and it lies in the closed subscheme `V(J)`. -/
theorem exists_isCocharacterLimit_cocharacter {J : Set A}
    (h : letI := Corestrict (A := A) π
      ∀ a χ, x (Comodule.weightProj k X A χ a) ≠ 0 →
        0 ≤ (ψ χ).toAdd ∧ (a ∈ J → 0 < (ψ χ).toAdd)) :
    ∃ y : A →ₐ[k] S, IsCocharacterLimit (π.cocharacter ψ) x y ∧ ∀ a ∈ J, y a = 0 := by
  let := Corestrict (A := A) π
  let f : A →ₐ[k] LaurentPolynomial S :=
    ((IsScalarTower.toAlgHom k S (LaurentPolynomial S)).comp x).pointAct
      (genericPoint S (π.cocharacter ψ))
  -- A nonzero coefficient of `x · ψ(t)` comes from a weight component.
  have hcoeff (a : A) (n : ℤ) (hn : (f a).coeff n ≠ 0) : 0 ≤ n ∧ (a ∈ J → 0 < n) := by
    rw [← Comodule.weightDecomposition_sum (R := k) (G := X) a, Finsupp.sum, map_sum,
      AddMonoidAlgebra.coeff_sum, sum_apply] at hn
    obtain ⟨χ, -, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Comodule.weightDecomposition_apply, pointAct_genericPoint_cocharacter_apply
      (Comodule.weightProj_mem_weightSpace (R := k) χ a), LaurentPolynomial.coeff_C_mul_T,
      ite_ne_right_iff] at hχ
    exact hχ.1 ▸ h a χ hχ.2
  obtain ⟨F, hF⟩ := exists_algHom_toLaurent_comp_eq_iff.mpr fun a n hn ↦
    by_contra fun h ↦ (hcoeff a n h).1.not_gt hn
  refine ⟨_, ⟨F, hF, rfl⟩, fun a ha ↦ ?_⟩
  have h0 : (f a).coeff (0 : ℕ) = 0 := by_contra fun h ↦ ((hcoeff a 0 h).2 ha).false
  rw [← hF, AlgHom.comp_apply, AlgHom.restrictScalars_apply, toLaurentAlg_apply,
    LaurentPolynomial.coeff_toLaurent_natCast] at h0
  simpa [coeff_zero_eq_eval_zero] using h0

/-- **The existence of limits in terms of weights.** Let `D(X)` act on `Spec A` through `D(X) → G`,
and let `ψ` be a cocharacter of `D(X)`. The limit of `x` along `ψ` exists if and only if `ψ` pairs
nonnegatively with each weight `χ` such that the `χ`-component of some function does not vanish at
`x`. -/
theorem exists_isCocharacterLimit_cocharacter_iff :
    (∃ y : A →ₐ[k] S, IsCocharacterLimit (π.cocharacter ψ) x y) ↔
      letI := Corestrict (A := A) π
      ∀ a χ, x (Comodule.weightProj k X A χ a) ≠ 0 → 0 ≤ (ψ χ).toAdd := by
  let := Corestrict (A := A) π
  refine ⟨fun ⟨_, F, hF, _⟩ a χ hx ↦ by_contra fun hψ ↦ hx ?_, fun h ↦ ?_⟩
  · have h := exists_algHom_toLaurent_comp_eq_iff.mp ⟨F, hF⟩ (Comodule.weightProj k X A χ a) _
      (not_le.mp hψ)
    rwa [pointAct_genericPoint_cocharacter_apply
      (Comodule.weightProj_mem_weightSpace (R := k) χ a), LaurentPolynomial.coeff_C_mul_T,
      ite_eq_left rfl] at h
  · obtain ⟨y, hy, -⟩ := exists_isCocharacterLimit_cocharacter (J := ∅) fun a χ hx ↦
      ⟨h a χ hx, fun ha ↦ ha.elim⟩
    exact ⟨y, hy⟩

end Weights

end BialgHom
