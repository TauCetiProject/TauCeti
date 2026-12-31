/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.WeightSpace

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
