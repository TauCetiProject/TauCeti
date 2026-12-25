/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Basic
import TauCeti.Algebra.Group.Hom.TwistedNorm.Commute
import TauCeti.GroupTheory.Divisible.Extension

/-!
# The real part of a semisimple point relative to a torus

Let `π` be the coordinate map of a homomorphism `φ : D(X) → G`, for instance the inclusion of the
dual maximal torus in an L-group, and let `s` be a rational point of `G`. A real cocharacter
`ν : X → ℝ` is a *real part* of `s` along `φ` when some power `s ^ n` with `n ≠ 0` is a torus point
`φ(t)` and `n ν` is the real part `x ↦ log_q |x(t)|` of `t`
(`TauCeti.DiagonalizableGroup.HasRealPart`).

Passing to a power removes elements of finite order. If `f` has finite order and commutes with
`φ(t)`, then `φ(t) f` has the same real part as `t`. This is the shape `(t, Fr)` of the Satake
parameter of an unramified representation of a group that need not be split: `t` is fixed by
Frobenius, and `Fr` acts through a finite quotient.

When `D(X) → G` is a closed immersion the real part is unique if it exists. A point `g` normalizing
`D(X)` acts on the characters by an automorphism `w`, and conjugation by `g⁻¹` replaces `ν` by
`ν ∘ w`. So `ν` is fixed by the action of every normalizing point commuting with `s`, and two
representatives `φ(t) f` and `φ(t') f` of the same class under the normalizer have real parts in the
same orbit of the centralizer of `f` in the Weyl group.

## Main definitions

* `TauCeti.DiagonalizableGroup.HasRealPart ι q π s ν`: `ν` is a real part of the point `s`.

## Main results

* `TauCeti.DiagonalizableGroup.HasRealPart.mul_of_pow_eq_one`: factors of finite order do not
  contribute to the real part.
* `TauCeti.DiagonalizableGroup.HasRealPart.unique`: uniqueness along a closed immersion.
* `TauCeti.DiagonalizableGroup.exists_hasRealPart_iff`: a point has a real part exactly when a
  nonzero power of it is a point of the torus.
* `TauCeti.DiagonalizableGroup.hasRealPart_pow_pow_iff`: compatibility with replacing `(q, s)` by
  `(q ^ d, s ^ d)`.
* `TauCeti.DiagonalizableGroup.HasRealPart.inv_mul_mul`: the effect of conjugation by the
  normalizer.
* `TauCeti.DiagonalizableGroup.realPart_eq_comp_of_conj_mul`: the real parts of two Frobenius-fixed
  representatives of a class differ by an element of the relative Weyl group.
* `TauCeti.DiagonalizableGroup.exists_conj_mapDomain_mul_eq`: over an algebraically closed field
  every point `φ(t₀) f` of a torus coset is conjugate under the torus to some `φ(t) f` with `φ(t)`
  commuting with `f`.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, (5.1), and §6.
* A. Borel, *Automorphic L-functions*, §6, for representatives of semisimple classes in the coset of
  a Frobenius.
-/

public section

open WithConv

namespace TauCeti.DiagonalizableGroup

section Group

variable {k H X : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Group X]
variable (ι : k →+* ℂ) (q : ℝ) (π : H →ₐc[k] MonoidAlgebra k X)

/-- The real cocharacter `ν` is a **real part** of the rational point `s` along the homomorphism
`φ : D(X) → G` with coordinate map `π`: some power `s ^ n` with `n ≠ 0` is a torus point `φ(t)`, and
`n ν` is the real part of `t`. -/
def HasRealPart (s : WithConv (H →ₐ[k] k)) (ν : Additive X →+ ℝ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∃ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
    s ^ n = BialgHom.mapDomain π t ∧ n • ν = realPart ι q (charOfPoint t.ofConv)

theorem hasRealPart_iff {s : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ} :
    HasRealPart ι q π s ν ↔ ∃ n : ℕ, n ≠ 0 ∧ ∃ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
      s ^ n = BialgHom.mapDomain π t ∧ n • ν = realPart ι q (charOfPoint t.ofConv) :=
  Iff.rfl

/-- A point of the torus has the real part of the corresponding character. -/
theorem hasRealPart_mapDomain (t : WithConv (MonoidAlgebra k X →ₐ[k] k)) :
    HasRealPart ι q π (BialgHom.mapDomain π t) (realPart ι q (charOfPoint t.ofConv)) :=
  ⟨1, one_ne_zero, t, pow_one _, one_nsmul _⟩

/-- A point of finite order has real part `0`. -/
theorem hasRealPart_zero_of_pow_eq_one {f : WithConv (H →ₐ[k] k)} {m : ℕ} (hm : m ≠ 0)
    (hf : f ^ m = 1) : HasRealPart ι q π f 0 := by
  refine ⟨m, hm, 1, by rw [hf, map_one], ?_⟩
  rw [smul_zero, ← pointsMulEquiv_apply, map_one, realPart_one]

/-- A point has a real part exactly when a nonzero power of it is a point of the torus. -/
theorem exists_hasRealPart_iff {s : WithConv (H →ₐ[k] k)} :
    (∃ ν, HasRealPart ι q π s ν) ↔ ∃ n : ℕ, n ≠ 0 ∧ s ^ n ∈ (BialgHom.mapDomain π).range := by
  constructor
  · rintro ⟨-, n, hn, t, ht, -⟩
    exact ⟨n, hn, t, ht.symm⟩
  · rintro ⟨n, hn, t, ht⟩
    refine ⟨(n : ℝ)⁻¹ • realPart ι q (charOfPoint t.ofConv), n, hn, t, ht.symm,
      AddMonoidHom.ext fun x ↦ ?_⟩
    simp [hn]

namespace HasRealPart

variable {ι q π} {s f : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ}

/-- The `m`-th power of a point with real part `ν` has real part `m ν`. -/
theorem pow (h : HasRealPart ι q π s ν) (m : ℕ) : HasRealPart ι q π (s ^ m) (m • ν) := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  refine ⟨n, hn, t ^ m, by rw [pow_right_comm, ht, map_pow], ?_⟩
  rw [← pointsMulEquiv_apply, map_pow, realPart_pow, pointsMulEquiv_apply, ← hν, smul_comm]

/-- The inverse of a point with real part `ν` has real part `-ν`. -/
theorem inv (h : HasRealPart ι q π s ν) : HasRealPart ι q π s⁻¹ (-ν) := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  refine ⟨n, hn, t⁻¹, by rw [inv_pow, ht, map_inv], ?_⟩
  rw [← pointsMulEquiv_apply, map_inv, realPart_inv, pointsMulEquiv_apply, ← hν, smul_neg]

/-- **Factors of finite order do not contribute to the real part.** If `f` has finite order and
commutes with `s`, then every real part of `s` is one of `s * f`. For `s = φ(t)` with `t` fixed by
Frobenius and `f` the image of Frobenius, `s * f` is the Satake parameter `(t, Fr)`. -/
theorem mul_of_pow_eq_one (h : HasRealPart ι q π s ν) (hsf : Commute s f) {m : ℕ} (hm : m ≠ 0)
    (hf : f ^ m = 1) : HasRealPart ι q π (s * f) ν := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  refine ⟨n * m, mul_ne_zero hn hm, t ^ m, ?_, ?_⟩
  · rw [hsf.mul_pow, pow_mul, ht, mul_comm n m, pow_mul, hf, one_pow, mul_one, map_pow]
  · rw [← pointsMulEquiv_apply, map_pow, realPart_pow, pointsMulEquiv_apply, ← hν, mul_comm,
      mul_smul]

/-- **Uniqueness of the real part**, when the torus maps injectively on rational points. -/
theorem unique (hπ : Function.Injective (BialgHom.mapDomain (A := k) π)) {ν' : Additive X →+ ℝ}
    (h : HasRealPart ι q π s ν) (h' : HasRealPart ι q π s ν') : ν = ν' := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  obtain ⟨m, hm, u, hu, hν'⟩ := h'
  have htu : t ^ m = u ^ n := hπ (by rw [map_pow, map_pow, ← ht, ← hu, pow_right_comm])
  have := congrArg (fun z ↦ realPart ι q (pointsMulEquiv z)) htu
  simp only [map_pow, realPart_pow, pointsMulEquiv_apply, ← hν, ← hν', smul_smul] at this
  refine AddMonoidHom.ext fun x ↦ ?_
  have hx := DFunLike.congr_fun this x
  rw [smul_apply, smul_apply, mul_comm n m] at hx
  exact smul_right_injective ℝ (mul_ne_zero hm hn) hx

end HasRealPart

/-- Replacing `q` and `s` by their `d`-th powers does not change the real parts. This is the effect
of passing to a place of residue degree `d`. -/
theorem hasRealPart_pow_pow_iff {s : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ} {d : ℕ}
    (hd : d ≠ 0) : HasRealPart ι (q ^ d) π (s ^ d) ν ↔ HasRealPart ι q π s ν := by
  constructor
  · rintro ⟨n, hn, t, ht, hν⟩
    refine ⟨d * n, mul_ne_zero hd hn, t, by rw [pow_mul, ht], ?_⟩
    rw [mul_smul, hν, nsmul_realPart_pow ι q _ hd]
  · rintro ⟨n, hn, t, ht, hν⟩
    refine ⟨n, hn, t ^ d, by rw [pow_right_comm, ht, map_pow], ?_⟩
    rw [← pointsMulEquiv_apply, map_pow, realPart_pow_pow ι q _ hd, pointsMulEquiv_apply, hν]

end Group

section Normalizer

variable {k H X : Type*} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] [CommRing H]
  [HopfAlgebra k H] [CommGroup X]
variable {ι : k →+* ℂ} {q : ℝ} {π : H →ₐc[k] MonoidAlgebra k X} {hπ : Function.Surjective π}
variable {s : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ}

open BialgHom

/-- **Equivariance of the real part.** If `g` normalizes the torus and acts on its characters by
`w`, then conjugation by `g⁻¹` carries a point with real part `ν` to a point with real part
`ν ∘ w`. -/
theorem HasRealPart.inv_mul_mul (h : HasRealPart ι q π s ν) (g : normalizerPoints π hπ) :
    HasRealPart ι q π ((g : WithConv (H →ₐ[k] k))⁻¹ * s * g)
      (ν.comp (normalizerCharacterHom π hπ g).toMonoidHom.toAdditive) := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  refine ⟨n, hn, toConv (point ((charOfPoint t.ofConv).comp
    (normalizerCharacterHom π hπ g).toMonoidHom)), ?_, ?_⟩
  · rw [← inv_mul_mapDomain_mul, ← ht]
    simpa using conj_pow (a := (g : WithConv (H →ₐ[k] k))⁻¹) (b := s) (i := n)
  · rw [ofConv_toConv, charOfPoint_point, realPart_comp, ← hν, AddMonoidHom.smul_comp]

/-- The real part of `s` is fixed by the action on characters of every normalizing point that
commutes with `s`. For `s = φ(t) f` itself in the normalizer, it is fixed by the action of `f`. -/
theorem HasRealPart.comp_normalizerCharacterHom_eq_self (h : HasRealPart ι q π s ν)
    (g : normalizerPoints π hπ) (hg : Commute (g : WithConv (H →ₐ[k] k)) s) :
    ν.comp (normalizerCharacterHom π hπ g).toMonoidHom.toAdditive = ν := by
  refine HasRealPart.unique (mapDomain_injective_of_surjective π hπ) ?_ h
  simpa [mul_assoc, ← hg.eq] using h.inv_mul_mul g

/-- **The real part of a class is well defined up to the relative Weyl group.** Let `f` be a
normalizing point of finite order, such as the image of Frobenius, and let `t` and `t'` be torus
points commuting with `f`. If a normalizing point `g` conjugates `φ(t) f` to `φ(t') f`, then its
action `w` on the characters commutes with that of `f`, and the real part of `t'` is that of `t`
composed with `w`. -/
theorem realPart_eq_comp_of_conj_mul {t t' : WithConv (MonoidAlgebra k X →ₐ[k] k)}
    (g f : normalizerPoints π hπ) {m : ℕ} (hm : m ≠ 0) (hf : f ^ m = 1)
    (ht : Commute (mapDomainToNormalizer π hπ t) f)
    (ht' : Commute (mapDomainToNormalizer π hπ t') f)
    (h : g⁻¹ * (mapDomainToNormalizer π hπ t * f) * g = mapDomainToNormalizer π hπ t' * f) :
    Commute (normalizerCharacterHom π hπ g) (normalizerCharacterHom π hπ f) ∧
      realPart ι q (charOfPoint t'.ofConv) = (realPart ι q (charOfPoint t.ofConv)).comp
        (normalizerCharacterHom π hπ g).toMonoidHom.toAdditive := by
  constructor
  · have hw := congrArg (normalizerCharacterHom π hπ) h
    simp only [map_mul, map_inv, normalizerCharacterHom_mapDomainToNormalizer, one_mul] at hw
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hw
    exact hw.symm
  · have hf' : (f : WithConv (H →ₐ[k] k)) ^ m = 1 := by
      rw [← Subgroup.coe_pow, hf, Subgroup.coe_one]
    have hc {u : WithConv (MonoidAlgebra k X →ₐ[k] k)}
        (hu : Commute (mapDomainToNormalizer π hπ u) f) :
        Commute (mapDomain π u) (f : WithConv (H →ₐ[k] k)) := by
      simpa using hu.map (normalizerPoints π hπ).subtype
    have key := ((hasRealPart_mapDomain ι q π t).mul_of_pow_eq_one (hc ht) hm hf').inv_mul_mul g
    refine HasRealPart.unique (mapDomain_injective_of_surjective π hπ)
      ((hasRealPart_mapDomain ι q π t').mul_of_pow_eq_one (hc ht') hm hf') ?_
    have h' := congrArg Subtype.val h
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_mapDomainToNormalizer] at h'
    rwa [h'] at key

/-- **Frobenius-fixed representatives.** Let `f` be a normalizing point of finite order. If `X` is
torsion-free and `kˣ` is divisible, for instance when `k` is algebraically closed, then every point
`φ(t₀) f` is conjugate by a torus point to some `φ(t) f` with `φ(t)` commuting with `f`. -/
theorem exists_conj_mapDomain_mul_eq [IsMulTorsionFree X] [IsRootableBy kˣ ℕ]
    (f : normalizerPoints π hπ) {m : ℕ} (hm : m ≠ 0) (hf : f ^ m = 1)
    (t₀ : WithConv (MonoidAlgebra k X →ₐ[k] k)) :
    ∃ y t : WithConv (MonoidAlgebra k X →ₐ[k] k),
      Commute (mapDomain π t) f ∧
        mapDomain π y * (mapDomain π t₀ * f) * (mapDomain π y)⁻¹ = mapDomain π t * f := by
  -- `P` sends a character to the torus point it defines, and conjugation by `f` acts through `τ`.
  let P : (X →* kˣ) →* WithConv (H →ₐ[k] k) :=
    (mapDomain π).comp (pointsMulEquiv (R := k) (A := k) (G := X)).symm.toMonoidHom
  let w : X →* X := (normalizerCharacterHom π hπ f⁻¹).toMonoidHom
  let τ : (X →* kˣ) →* (X →* kˣ) := MonoidHom.compHom' w
  have hP (χ : X →* kˣ) : (f : WithConv (H →ₐ[k] k)) * P χ = P (τ χ) * f := by
    have := inv_mul_mapDomain_mul π hπ f⁻¹ (toConv (point χ))
    rw [ofConv_toConv, charOfPoint_point, Subgroup.coe_inv, inv_inv, mul_inv_eq_iff_eq_mul] at this
    exact this
  have hw : normalizerCharacterHom π hπ f⁻¹ ^ m = 1 := by
    rw [← map_pow, inv_pow, hf, inv_one, map_one]
  have hτ (n : ℕ) (χ : X →* kˣ) (x : X) :
      (⇑τ)^[n] χ x = χ ((normalizerCharacterHom π hπ f⁻¹ ^ n) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ]; exact ih _
  obtain ⟨δ, hδ⟩ := (charOfPoint t₀.ofConv).exists_pow_eq_of_isRootableBy hm
  obtain ⟨y, hy⟩ := τ.exists_mul_pow_mul_inv_apply_eq_twistedNorm m δ
  have hfix : τ (τ.twistedNorm m δ) = τ.twistedNorm m δ :=
    τ.apply_twistedNorm_eq_self (MonoidHom.ext fun x ↦ by rw [hτ, hw]; rfl)
      fun i _ ↦ mul_comm δ ((⇑τ)^[i] δ)
  have ht₀ : mapDomain π t₀ = P (δ ^ m) := by
    rw [hδ]
    exact congrArg (mapDomain π)
      ((pointsMulEquiv (R := k) (A := k) (G := X)).symm_apply_apply t₀).symm
  refine ⟨pointsMulEquiv.symm y, pointsMulEquiv.symm (τ.twistedNorm m δ), ?_, ?_⟩
  · have h := hP (τ.twistedNorm m δ)
    rw [hfix] at h
    exact h.symm
  · -- By definition `P χ` is the image under `φ` of the point with character `χ`.
    change P y * (mapDomain π t₀ * f) * (P y)⁻¹ = P (τ.twistedNorm m δ) * f
    rw [ht₀, ← hy, mul_assoc, mul_assoc, ← map_inv, hP, map_mul, map_mul, map_inv τ, mul_assoc,
      mul_assoc]

end Normalizer

end TauCeti.DiagonalizableGroup
