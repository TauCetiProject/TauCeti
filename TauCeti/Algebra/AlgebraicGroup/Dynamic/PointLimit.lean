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

Let the affine group `G = Spec H` act on `X = Spec A` from the right, by a comodule algebra
structure on `A`. Let `λ : 𝔾ₘ → G` be a cocharacter. A point `q` of `X` is the **limit of the point
`p` along `λ`** if the morphism `t ↦ p · λ(t)` from `𝔾ₘ` to `X` extends to the affine line, with the
value `q` at `t = 0`.

For the action of `G` on itself by conjugation, these are the limits that define the dynamic
parabolic subgroups.

If `λ` is a cocharacter of a diagonalizable group `D(X) → G`, then the weights of the functions that
do not vanish at `p` decide whether the limit exists: it exists if `λ` pairs nonnegatively with each
of these weights.

## Main definitions

* `TauCeti.ComoduleAlgebra.IsCocharacterLimit`: the point `q` is the limit of `p` along `λ`.

## Main results

* `TauCeti.ComoduleAlgebra.IsCocharacterLimit.unique`: the limit is unique.
* `TauCeti.ComoduleAlgebra.isCocharacterLimit_conjCocharacter_iff`: limits along a conjugate
  cocharacter.
* `TauCeti.ComoduleAlgebra.IsCocharacterLimit.ker_orbitAlgHom_le`: the limit of a rational point
  lies in the closure of its orbit.
* `TauCeti.ComoduleAlgebra.exists_isCocharacterLimit_cocharacter`: the existence of a limit, in
  terms of weights.

## References

* G. R. Kempf, *Instability in invariant theory*, Annals of Mathematics 108 (1978), 299–316.
* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 2, §1.
-/

public section

open Polynomial TauCeti.Cocharacter WithConv
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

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
  have ha' : orbitAlgHom H x a = 0 := ha
  have h0 : F a = 0 := toLaurent_injective <| by
    simpa [ha'] using
      DFunLike.congr_fun (hF.trans (comp_orbitAlgHom (genericPoint R l).ofConv x).symm) a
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
  · rw [AlgHom.comp_pointAct, hF, BialgHom.genericPoint_conjCocharacter, AlgHom.pointAct_mul,
      AlgHom.pointAct_mul, AlgHom.comp_pointAct, AlgHom.mapValue_mapValue_ofId,
      AlgHom.mapValue_mapValue_ofId, map_inv]
  · rw [AlgHom.comp_pointAct, AlgHom.mapValue_mapValue_ofId]

/-- **Limits along a conjugate cocharacter.** The point `q` is the limit of `p` along `gλg⁻¹`
exactly when `q · g` is the limit of `p · g` along `λ`. -/
theorem isCocharacterLimit_conjCocharacter_iff (g : WithConv (H →ₐ[R] R)) :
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

variable {k H A X : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [Semiring A] [Algebra k A]
  [ComoduleAlgebra k H A] [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {x : A →ₐ[k] k}
  {ψ : X →* Multiplicative ℤ}

/-- **Limits and weights.** Let `D(X)` act on `Spec A` through `D(X) → G`, and let `ψ` be a
cocharacter of `D(X)`. Suppose that `ψ` pairs nonnegatively with the weight of each weight component
of a function that does not vanish at `x`, and positively if the function is in `J`. Then the limit
of `x` along `ψ` exists, and it lies in the closed subscheme `V(J)`. -/
theorem exists_isCocharacterLimit_cocharacter {J : Set A}
    (h : letI := Corestrict (A := A) π
      ∀ a χ, x (Comodule.weightProj k X A χ a) ≠ 0 →
        0 ≤ (ψ χ).toAdd ∧ (a ∈ J → 0 < (ψ χ).toAdd)) :
    ∃ y : A →ₐ[k] k, IsCocharacterLimit (π.cocharacter ψ) x y ∧ ∀ a ∈ J, y a = 0 := by
  let := Corestrict (A := A) π
  let φ : MonoidAlgebra k X →ₐc[k] LaurentPolynomial k :=
    (BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ
  let ω : A →ₐ[k] MonoidAlgebra k X := orbitAlgHom (MonoidAlgebra k X) x
  have hφ : (φ : MonoidAlgebra k X →ₐ[k] LaurentPolynomial k).comp ω =
      ((Algebra.ofId k (LaurentPolynomial k)).comp x).pointAct
        (genericPoint k (π.cocharacter ψ)) := by
    rw [comp_orbitAlgHom, pointAct_corestrict, BialgHom.genericPoint_self,
      ← BialgHom.cocharacter_id_comp, BialgHom.mapDomain_apply]
    rfl
  -- The coefficients of `x · ψ(t)` are sums of coefficients of weight components.
  have hcoeff (a : A) (n : ℤ) (hn : (φ (ω a)).coeff n ≠ 0) : 0 ≤ n ∧ (a ∈ J → 0 < n) := by
    have hψ : (φ (ω a)).coeff n = (MonoidAlgebra.mapDomain ψ (ω a)).coeff (.ofAdd n) := by
      have h := DFunLike.congr_fun ((BialgHom.id k
        (MonoidAlgebra k X)).toMultiplicativeBialgEquiv_comp_cocharacter ψ) (ω a)
      have h' := congrArg (fun f ↦ f.coeff (.ofAdd n)) h
      rw [BialgHom.comp_apply, BialgHom.comp_apply, BialgHom.id_apply] at h'
      simpa [AddMonoidAlgebra.coeff_toMultiplicativeBialgEquiv_apply,
        Finsupp.mapDomain_apply_of_injective Multiplicative.ofAdd.injective] using h'
    rw [hψ, MonoidAlgebra.coeff_mapDomain] at hn
    obtain ⟨χ, hχ, hχn⟩ : .ofAdd n ∈ ψ '' (ω a).coeff.support :=
      by_contra fun h' ↦ hn (Finsupp.mapDomain_of_notMem_image_support h')
    rw [← toAdd_ofAdd n, ← hχn]
    exact h a χ (by simpa [ω] using hχ)
  obtain ⟨F, hF⟩ := exists_algHom_toLaurent_comp_eq_iff
    (f := (φ : MonoidAlgebra k X →ₐ[k] LaurentPolynomial k).comp ω).mpr fun a n hn ↦
      by_contra fun h ↦ (hcoeff a n h).1.not_gt hn
  refine ⟨_, ⟨F, hF.trans hφ, rfl⟩, fun a ha ↦ ?_⟩
  have h0 : (toLaurent (F a)).coeff (0 : ℕ) = 0 := by
    rw [show toLaurent (F a) = φ (ω a) from DFunLike.congr_fun hF a]
    exact by_contra fun h ↦ ((hcoeff a 0 h).2 ha).false
  rw [LaurentPolynomial.coeff_toLaurent_natCast] at h0
  simpa [coeff_zero_eq_eval_zero] using h0

end Weights

end TauCeti.ComoduleAlgebra
