/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Genus-one models of degree four

A genus-one model of degree four over a commutative ring `R` is an ordered pair `(Q₁, Q₂)` of
quadratic forms in four variables; when it is non-singular over a field, the intersection of the
quadrics `Q₁ = Q₂ = 0` in `ℙ³` is a curve of genus one with a divisor of degree four, its
hyperplane section. The group `𝒢₄(R) = GL₂(R) × GL₄(R)` acts on such pairs: `[M, N]` replaces
`(Q₁, Q₂)` by `(m₁₁Q₁ + m₁₂Q₂, m₂₁Q₁ + m₂₂Q₂)` and substitutes `xⱼ ← ∑ᵢ nᵢⱼ xᵢ`. Its determinant
is `det M det N`; it is the character for which the invariants `c₄`, `c₆` and `Δ` of a quadric
intersection are relative invariants of weights four, six and twelve (Fisher, §4).

The central torus `t ↦ [t⁻² I₂, t I₄]` lies in the kernel of the determinant and acts trivially on
pairs of quadratic forms, since substituting `t x` multiplies a quadratic form by `t²`.

The action is a representation `QuadricPair.rep` of `𝒢₄(R)` on all pairs of polynomials in four
variables, and the pairs of quadratic forms form the subrepresentation `QuadricPair.models`.

## Main definitions

* `TauCeti.GenusOneModel.QuadricPair.rep`: the representation of `GL₂(R) × GL₄(R)` on pairs of
  polynomials in four variables.
* `TauCeti.GenusOneModel.QuadricPair.models`: the subrepresentation of pairs of quadratic forms.
* `TauCeti.GenusOneModel.QuadricPair.det`: the determinant character `[M, N] ↦ det M det N`.
* `TauCeti.GenusOneModel.QuadricPair.scalar`: the central torus `t ↦ [t⁻² I₂, t I₄]`.

## Main results

* `TauCeti.GenusOneModel.QuadricPair.det_scalar`: the central torus has determinant one.
* `TauCeti.GenusOneModel.QuadricPair.rep_scalar_apply`: the central torus fixes every pair of
  quadratic forms.
* `TauCeti.GenusOneModel.QuadricPair.scalar_mem_center`,
  `TauCeti.GenusOneModel.QuadricPair.scalar_injective`: it is a central copy of `Rˣ`.
* `TauCeti.GenusOneModel.QuadricPair.map_rep`, `TauCeti.GenusOneModel.QuadricPair.det_map`,
  `TauCeti.GenusOneModel.QuadricPair.map_mem_models`: the action, the determinant and the models
  commute with base change along a ring homomorphism.

## References

* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, §§3–4.
* J. E. Cremona, T. A. Fisher, M. Stoll, *Minimisation and reduction of 2-, 3- and 4-coverings
  of elliptic curves*, Algebra Number Theory 4 (2010), 763–820, Definitions 2.1–2.4.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.GenusOneModel.QuadricPair

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The action of `𝒢₄(R) = GL₂(R) × GL₄(R)` on pairs of polynomials in four variables: `[M, N]`
substitutes `xⱼ ← ∑ᵢ nᵢⱼ xᵢ` in both entries and then replaces `(Q₁, Q₂)` by
`(m₁₁Q₁ + m₁₂Q₂, m₂₁Q₁ + m₂₂Q₂)`. -/
noncomputable def rep :
    Representation R (GL (Fin 2) R × GL (Fin 4) R) (Fin 2 → MvPolynomial (Fin 4) R) where
  toFun g :=
    { toFun Q i := ∑ j, (g.1 : Matrix (Fin 2) (Fin 2) R) i j •
        polynomialAction (g.2 : Matrix (Fin 4) (Fin 4) R) (Q j)
      map_add' Q Q' := funext fun i ↦ by simp [Finset.sum_add_distrib]
      map_smul' c Q := funext fun i ↦ by simp [smul_comm c] }
  map_one' := LinearMap.ext fun Q ↦ funext fun i ↦ by simp [Matrix.one_apply]
  map_mul' g h := LinearMap.ext fun Q ↦ funext fun i ↦ by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, LinearMap.coe_mk, AddHom.coe_mk,
      mul_apply_eq_comp, polynomialAction_mul_apply, map_sum, map_smul, Finset.smul_sum,
      Matrix.mul_apply, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]

variable {R}

/-- Row `i` combines the two polynomials after substitution by the second matrix. -/
@[simp]
theorem rep_apply (g : GL (Fin 2) R × GL (Fin 4) R) (Q : Fin 2 → MvPolynomial (Fin 4) R)
    (i : Fin 2) :
    rep R g Q i =
      ∑ j, (g.1 : Matrix (Fin 2) (Fin 2) R) i j •
        polynomialAction (g.2 : Matrix (Fin 4) (Fin 4) R) (Q j) :=
  (rfl)

variable (R) in
/-- The **genus-one models of degree four**, the pairs of quadratic forms in four variables, as a
subrepresentation of `QuadricPair.rep`. -/
noncomputable def models : Subrepresentation (rep R) where
  toSubmodule := Submodule.pi Set.univ fun _ ↦ homogeneousSubmodule (Fin 4) R 2
  apply_mem_toSubmodule g Q hQ i _ := by
    rw [rep_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ <|
      (mem_homogeneousSubmodule 2 _).mpr <|
        ((mem_homogeneousSubmodule 2 _).mp (hQ j (Set.mem_univ j))).polynomialAction _

/-- A pair belongs to the model space exactly when both entries are homogeneous of degree two. -/
@[simp]
theorem mem_models_iff {Q : Fin 2 → MvPolynomial (Fin 4) R} :
    Q ∈ models R ↔ ∀ i, (Q i).IsHomogeneous 2 :=
  Submodule.mem_pi.trans <| by simp [mem_homogeneousSubmodule]

variable (R) in
/-- The **central torus** `t ↦ [t⁻² I₂, t I₄]` of `𝒢₄(R)`. It fixes every pair of quadratic
forms (`QuadricPair.rep_scalar_apply`). -/
noncomputable def scalar : Rˣ →* GL (Fin 2) R × GL (Fin 4) R :=
  ((GeneralLinearGroup.scalar (Fin 2)).comp ((powMonoidHom 2).comp (MonoidHom.id Rˣ)⁻¹)).prod
    (GeneralLinearGroup.scalar (Fin 4))

/-- The central parameter `t` scales equations by `t⁻²` and variables by `t`. -/
@[simp]
theorem scalar_apply (t : Rˣ) :
    scalar R t =
      (GeneralLinearGroup.scalar (Fin 2) (t⁻¹ ^ 2), GeneralLinearGroup.scalar (Fin 4) t) :=
  (rfl)

/-- The central torus `[t⁻² I₂, t I₄]` fixes every pair of quadratic forms. -/
theorem rep_scalar_apply (t : Rˣ) {Q : Fin 2 → MvPolynomial (Fin 4) R} (hQ : Q ∈ models R) :
    rep R (scalar R t) Q = Q := by
  rw [mem_models_iff] at hQ
  funext i
  simp only [rep_apply, scalar_apply, GeneralLinearGroup.coe_scalar,
    (hQ _).polynomialAction_scalar]
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, smul_smul, ← mul_pow]

/-- The central torus is a copy of `Rˣ` in `𝒢₄(R)`. -/
theorem scalar_injective : Function.Injective (scalar R) := fun s t h ↦ by
  have h := congrArg (fun g : GL (Fin 2) R × GL (Fin 4) R ↦ (g.2 : Matrix (Fin 4) (Fin 4) R) 0 0) h
  simpa [Units.ext_iff] using h

/-- Base change along a ring homomorphism sends pairs of quadratic forms to pairs of quadratic
forms. -/
theorem map_mem_models {S : Type*} [CommSemiring S] (φ : R →+* S)
    {Q : Fin 2 → MvPolynomial (Fin 4) R} (hQ : Q ∈ models R) :
    MvPolynomial.map φ ∘ Q ∈ models S := by
  rw [mem_models_iff] at hQ ⊢
  exact fun i ↦ (hQ i).map φ

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- The **determinant character** `[M, N] ↦ det M det N` of `𝒢₄(R)`. -/
noncomputable def det : GL (Fin 2) R × GL (Fin 4) R →* Rˣ :=
  GeneralLinearGroup.det.comp (MonoidHom.fst _ _) *
    GeneralLinearGroup.det.comp (MonoidHom.snd _ _)

variable {R}

/-- The character multiplies the determinants of the equation and variable changes. -/
@[simp]
theorem det_apply (g : GL (Fin 2) R × GL (Fin 4) R) :
    det R g = GeneralLinearGroup.det g.1 * GeneralLinearGroup.det g.2 :=
  (rfl)

/-- The central torus has determinant one: `det(t⁻² I₂) det(t I₄) = t⁻⁴ t⁴ = 1`. -/
theorem det_scalar (t : Rˣ) : det R (scalar R t) = 1 := by
  simp [← pow_mul]

/-- The central torus is central in `𝒢₄(R)`. -/
theorem scalar_mem_center (t : Rˣ) :
    scalar R t ∈ Subgroup.center (GL (Fin 2) R × GL (Fin 4) R) :=
  Subgroup.mem_center_iff.mpr fun g ↦
    Prod.ext (GeneralLinearGroup.scalar_commute _ g.1).symm
      (GeneralLinearGroup.scalar_commute t g.2).symm

/-- Base change along a ring homomorphism commutes with the action of `𝒢₄`. -/
theorem map_rep {S : Type*} [CommRing S] (φ : R →+* S) (g : GL (Fin 2) R × GL (Fin 4) R)
    (Q : Fin 2 → MvPolynomial (Fin 4) R) :
    MvPolynomial.map φ ∘ rep R g Q =
      rep S (GeneralLinearGroup.map φ g.1, GeneralLinearGroup.map φ g.2)
        (MvPolynomial.map φ ∘ Q) := by
  funext i
  simp [map_polynomialAction, smul_eq_C_mul]

/-- Base change along a ring homomorphism commutes with the determinant character. -/
theorem det_map {S : Type*} [CommRing S] (φ : R →+* S) (g : GL (Fin 2) R × GL (Fin 4) R) :
    det S (GeneralLinearGroup.map φ g.1, GeneralLinearGroup.map φ g.2) =
      Units.map (φ : R →* S) (det R g) := by
  ext
  simp [RingHom.map_det]

end CommRing

end TauCeti.GenusOneModel.QuadricPair
