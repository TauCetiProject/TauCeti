/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.Module.Torsion.Hom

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
`ν ∘ w`. So `ν` is fixed by the action of every normalizing point commuting with `s`. Let `f` be a
normalizing point of finite order, and let `φ(t)` and `φ(t')` commute with `f`. If `φ(t) f` and
`φ(t') f` are conjugate under the normalizer, then the real parts of `t` and `t'` differ by an
element of the Weyl group commuting with the action of `f`.

## Main definitions

* `TauCeti.DiagonalizableGroup.HasRealPart ι q π s ν`: `ν` is a real part of the point `s`.

## Main results

* `TauCeti.DiagonalizableGroup.HasRealPart.mul`: the real part of a product of commuting points.
* `TauCeti.DiagonalizableGroup.HasRealPart.mul_of_pow_eq_one`: factors of finite order do not
  contribute to the real part.
* `TauCeti.DiagonalizableGroup.HasRealPart.map`: functoriality in the group and the torus.
* `TauCeti.DiagonalizableGroup.HasRealPart.unique`: uniqueness along a closed immersion.
* `TauCeti.DiagonalizableGroup.exists_hasRealPart_iff`: a point has a real part exactly when a
  nonzero power of it is a point of the torus.
* `TauCeti.DiagonalizableGroup.hasRealPart_pow_iff` and
  `TauCeti.DiagonalizableGroup.hasRealPart_iff_of_pow_eq_pow`: the real parts of a point are
  determined by those of a nonzero power, so points with a common nonzero power have the same ones.
* `TauCeti.DiagonalizableGroup.hasRealPart_pow_pow_iff`: compatibility with replacing `(q, s)` by
  `(q ^ d, s ^ d)`.
* `TauCeti.DiagonalizableGroup.HasRealPart.inv_mul_mul` and
  `TauCeti.DiagonalizableGroup.HasRealPart.mapDomain_inv_mul_mul`: the effect of conjugation by the
  normalizer, taken in the group or in a group through which the torus is mapped.
* `TauCeti.DiagonalizableGroup.realPart_eq_comp_of_conj_mul`: the real parts of two Frobenius-fixed
  representatives conjugate under the normalizer of the torus differ by the action of the
  conjugating point on the characters.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, (5.1), and §6.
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
  rw [smul_zero, charOfPoint_convOne, realPart_one]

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

variable {ι q π} in
/-- A point has real part `ν` exactly when its `m`-th power has real part `m ν`, for `m ≠ 0`. -/
theorem hasRealPart_pow_iff {s : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ} {m : ℕ} (hm : m ≠ 0) :
    HasRealPart ι q π (s ^ m) (m • ν) ↔ HasRealPart ι q π s ν := by
  constructor
  · rintro ⟨n, hn, t, ht, hν⟩
    exact ⟨m * n, mul_ne_zero hm hn, t, by rw [pow_mul, ht], by rw [mul_comm, mul_smul, hν]⟩
  · rintro ⟨n, hn, t, ht, hν⟩
    refine ⟨n, hn, t ^ m, by rw [pow_right_comm, ht, map_pow], ?_⟩
    rw [charOfPoint_convPow, realPart_pow, ← hν, smul_comm]

variable {ι q π} in
/-- Two points with a common nonzero power have the same real parts. -/
theorem hasRealPart_iff_of_pow_eq_pow {s s' : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ} {m : ℕ}
    (hm : m ≠ 0) (h : s ^ m = s' ^ m) : HasRealPart ι q π s ν ↔ HasRealPart ι q π s' ν := by
  rw [← hasRealPart_pow_iff hm, h, hasRealPart_pow_iff hm]

namespace HasRealPart

variable {ι q π} {s f : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ}

/-- The `m`-th power of a point with real part `ν` has real part `m ν`. -/
theorem pow (h : HasRealPart ι q π s ν) (m : ℕ) : HasRealPart ι q π (s ^ m) (m • ν) := by
  obtain rfl | hm := eq_or_ne m 0
  · simpa using hasRealPart_zero_of_pow_eq_one ι q π one_ne_zero (one_pow 1)
  · exact (hasRealPart_pow_iff hm).2 h

/-- The inverse of a point with real part `ν` has real part `-ν`. -/
theorem inv (h : HasRealPart ι q π s ν) : HasRealPart ι q π s⁻¹ (-ν) := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  refine ⟨n, hn, t⁻¹, by rw [inv_pow, ht, map_inv], ?_⟩
  rw [charOfPoint_convInv, realPart_inv, ← hν, smul_neg]

/-- If `s` and `f` commute and have real parts `ν` and `ν'`, then `s * f` has real part
`ν + ν'`. -/
theorem mul {ν' : Additive X →+ ℝ} (h : HasRealPart ι q π s ν) (h' : HasRealPart ι q π f ν')
    (hsf : Commute s f) : HasRealPart ι q π (s * f) (ν + ν') := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  obtain ⟨m, hm, u, hu, hν'⟩ := h'
  refine ⟨n * m, mul_ne_zero hn hm, t ^ m * u ^ n, ?_, ?_⟩
  · rw [hsf.mul_pow, pow_mul, pow_mul', ht, hu, map_mul, map_pow, map_pow]
  · simp only [charOfPoint_convMul, charOfPoint_convPow, realPart_mul, realPart_pow, ← hν, ← hν']
    module

/-- **Factors of finite order do not contribute to the real part.** If `f` has finite order and
commutes with `s`, then every real part of `s` is one of `s * f`. For `s = φ(t)` with `t` fixed by
Frobenius and `f` the image of Frobenius, `s * f` is the Satake parameter `(t, Fr)`. -/
theorem mul_of_pow_eq_one (h : HasRealPart ι q π s ν) (hsf : Commute s f) {m : ℕ} (hm : m ≠ 0)
    (hf : f ^ m = 1) : HasRealPart ι q π (s * f) ν :=
  (hasRealPart_iff_of_pow_eq_pow hm (by rw [hsf.mul_pow, hf, mul_one])).1 h

/-- **Functoriality of the real part.** Let a homomorphism `G' → G` with coordinate map `ψ` restrict
to the homomorphism `D(X') → D(X)` given by `f : X → X'`. If a point `s` of `G'` has real part `ν`
along `D(X') → G'`, then its image in `G` has real part `ν ∘ f` along `D(X) → G`. -/
theorem map {H' X' : Type*} [Semiring H'] [HopfAlgebra k H'] [Group X']
    {π' : H' →ₐc[k] MonoidAlgebra k X'} {s : WithConv (H' →ₐ[k] k)} {ν : Additive X' →+ ℝ}
    (h : HasRealPart ι q π' s ν) {ψ : H →ₐc[k] H'} {f : X →* X'}
    (hψ : (MonoidAlgebra.mapDomainBialgHom k f).comp π = π'.comp ψ) :
    HasRealPart ι q π (BialgHom.mapDomain ψ s) (ν.comp f.toAdditive) := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  refine ⟨n, hn, BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom k f) t, ?_, ?_⟩
  · have key := congr(BialgHom.mapDomain (A := k) $hψ t)
    simp only [BialgHom.mapDomain_comp, MonoidHom.comp_apply] at key
    rw [← map_pow, ht, key]
  · rw [BialgHom.mapDomain_apply, ofConv_toConv, charOfPoint_comp, realPart_comp, ← hν,
      AddMonoidHom.smul_comp]

/-- **Uniqueness of the real part**, when the torus maps injectively on rational points. -/
theorem unique (hπ : Function.Injective (BialgHom.mapDomain (A := k) π)) {ν' : Additive X →+ ℝ}
    (h : HasRealPart ι q π s ν) (h' : HasRealPart ι q π s ν') : ν = ν' := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  obtain ⟨m, hm, u, hu, hν'⟩ := h'
  have htu : t ^ m = u ^ n := hπ (by rw [map_pow, map_pow, ← ht, ← hu, pow_right_comm])
  have := congrArg (fun z ↦ realPart ι q (charOfPoint z.ofConv)) htu
  simp only [charOfPoint_convPow, realPart_pow, ← hν, ← hν', smul_smul, mul_comm n m] at this
  exact smul_right_injective _ (mul_ne_zero hm hn) this

end HasRealPart

/-- **The real part does not change under an embedding.** Let `G → G'` be a homomorphism, with
coordinate map `j`, that is injective on rational points. A point of `G` has the same real parts
along `D(X) → G` as its image in `G'` has along `D(X) → G → G'`. -/
theorem hasRealPart_comp_mapDomain_iff {H' : Type*} [Semiring H'] [HopfAlgebra k H']
    {j : H' →ₐc[k] H} (hj : Function.Injective (BialgHom.mapDomain (A := k) j))
    {s : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ} :
    HasRealPart ι q (π.comp j) (BialgHom.mapDomain j s) ν ↔ HasRealPart ι q π s ν := by
  simp only [hasRealPart_iff, BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← map_pow, hj.eq_iff]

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
    rw [charOfPoint_convPow, realPart_pow_pow ι q _ hd, hν]

end Group

section Normalizer

variable {k H X : Type*} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] [CommRing H]
  [HopfAlgebra k H] [CommGroup X]
variable {ι : k →+* ℂ} {q : ℝ} {π : H →ₐc[k] MonoidAlgebra k X} {hπ : Function.Surjective π}
variable {s : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ}

open BialgHom

/-- **Equivariance of the real part.** Let the torus be mapped to `G` through a homomorphism
`φ : N → G` with coordinate map `f`. If a point `g` of `N` normalizes the torus in `N` and acts on
its characters by `w`, then conjugation by `φ(g)⁻¹` carries a point of `G` with real part `ν` to a
point with real part `ν ∘ w`. -/
theorem HasRealPart.mapDomain_inv_mul_mul {H' : Type*} [Semiring H'] [HopfAlgebra k H']
    {f : H' →ₐc[k] H} {s : WithConv (H' →ₐ[k] k)} (h : HasRealPart ι q (π.comp f) s ν)
    (g : normalizerPoints π hπ) :
    HasRealPart ι q (π.comp f) ((mapDomain f (g : WithConv (H →ₐ[k] k)))⁻¹ * s * mapDomain f g)
      (ν.comp (normalizerCharacterHom π hπ g).toMonoidHom.toAdditive) := by
  obtain ⟨n, hn, t, ht, hν⟩ := h
  refine ⟨n, hn, toConv (point ((charOfPoint t.ofConv).comp
    (normalizerCharacterHom π hπ g).toMonoidHom)), ?_, ?_⟩
  · rw [mapDomain_comp, MonoidHom.comp_apply] at ht ⊢
    rw [← inv_mul_mapDomain_mul, map_mul, map_mul, map_inv, ← ht]
    simpa using conj_pow (a := (mapDomain f (g : WithConv (H →ₐ[k] k)))⁻¹) (b := s) (i := n)
  · rw [ofConv_toConv, charOfPoint_point, realPart_comp, ← hν, AddMonoidHom.smul_comp]

/-- If `g` normalizes the torus and acts on its characters by `w`, then conjugation by `g⁻¹` carries
a point with real part `ν` to a point with real part `ν ∘ w`. -/
theorem HasRealPart.inv_mul_mul (h : HasRealPart ι q π s ν) (g : normalizerPoints π hπ) :
    HasRealPart ι q π ((g : WithConv (H →ₐ[k] k))⁻¹ * s * g)
      (ν.comp (normalizerCharacterHom π hπ g).toMonoidHom.toAdditive) := by
  simpa using HasRealPart.mapDomain_inv_mul_mul (f := .id k H) (by simpa using h) g

/-- The real part of `s` is fixed by the action on characters of every normalizing point that
commutes with `s`. For `s = φ(t) f` itself in the normalizer, it is fixed by the action of `f`. -/
theorem HasRealPart.comp_normalizerCharacterHom_eq_self (h : HasRealPart ι q π s ν)
    (g : normalizerPoints π hπ) (hg : Commute (g : WithConv (H →ₐ[k] k)) s) :
    ν.comp (normalizerCharacterHom π hπ g).toMonoidHom.toAdditive = ν := by
  refine HasRealPart.unique (mapDomain_injective_of_surjective π hπ) ?_ h
  simpa [mul_assoc, ← hg.eq] using h.inv_mul_mul g

/-- **Real parts of Frobenius-fixed representatives conjugate under the normalizer** differ by the
action of the conjugating point on the characters. Let `f` be a normalizing point of finite order,
such as the image of Frobenius, and let `t` and `t'` be torus points commuting with `f`. If a
normalizing point `g` conjugates `φ(t) f` to `φ(t') f`, then the real part of `t'` is that of `t`
composed with the action `w` of `g` on the characters. This `w` commutes with the action of `f`
(`BialgHom.commute_normalizerCharacterHom_of_conj_mul`). -/
theorem realPart_eq_comp_of_conj_mul {t t' : WithConv (MonoidAlgebra k X →ₐ[k] k)}
    (g f : normalizerPoints π hπ) {m : ℕ} (hm : m ≠ 0) (hf : f ^ m = 1)
    (ht : Commute (mapDomainToNormalizer π hπ t) f)
    (ht' : Commute (mapDomainToNormalizer π hπ t') f)
    (h : g⁻¹ * (mapDomainToNormalizer π hπ t * f) * g = mapDomainToNormalizer π hπ t' * f) :
    realPart ι q (charOfPoint t'.ofConv) = (realPart ι q (charOfPoint t.ofConv)).comp
      (normalizerCharacterHom π hπ g).toMonoidHom.toAdditive := by
  have hf' : (f : WithConv (H →ₐ[k] k)) ^ m = 1 := by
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

end Normalizer

end TauCeti.DiagonalizableGroup
