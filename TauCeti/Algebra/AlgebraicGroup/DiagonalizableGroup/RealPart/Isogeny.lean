/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.Group.Hom.Powers

/-!
# Real parts of points and isogenies

Let `G' → G` be a homomorphism of affine groups whose kernel on rational points is finite, and
suppose that it restricts to a homomorphism `D(X') → D(X)`, for instance an isogeny of tori, given
by an injective homomorphism `f : X → X'` such that `X' / f(X)` has finite exponent. The main
example is the isogeny from the L-group of the adjoint group of a semisimple group to the L-group of
the group itself, with the maximal tori of the two dual groups. Restriction along `f` identifies the
real cocharacter spaces `Hom(X', ℝ)` and `Hom(X, ℝ)`. Under this identification a point of `G'` and
its image in `G` have the same real parts
(`TauCeti.DiagonalizableGroup.hasRealPart_mapDomain_iff`).

In particular the points of a fiber of `G' → G` have the same real parts
(`TauCeti.DiagonalizableGroup.hasRealPart_iff_of_mapDomain_eq`): both `1` and `-1` in `SL₂`, with
trivial image in `PGL₂`, have real part `0`. The kernel need not be central, and it is not assumed
that every rational point of `G` lifts to `G'`.

## Main results

* `TauCeti.DiagonalizableGroup.hasRealPart_iff_of_mapDomain_eq`: points of `G'` with the same image
  in `G` have the same real parts.
* `TauCeti.DiagonalizableGroup.hasRealPart_mapDomain_iff`: a point of `G'` has real part `ν` exactly
  when its image has real part `ν ∘ f`.
* `TauCeti.DiagonalizableGroup.HasRealPart.exists_of_mapDomain`: every real part of the image of a
  point comes from a real part of the point.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5.
-/

public section

open WithConv

namespace TauCeti.DiagonalizableGroup

variable {k H H' X X' : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Semiring H']
  [HopfAlgebra k H'] {ι : k →+* ℂ} {q : ℝ} {ψ : H →ₐc[k] H'}
  [Finite (BialgHom.mapDomain (A := k) ψ).ker]

/-- **The real part is constant on the fibers of a homomorphism with finite kernel.** -/
theorem hasRealPart_iff_of_mapDomain_eq [Group X'] {π' : H' →ₐc[k] MonoidAlgebra k X'}
    {s s' : WithConv (H' →ₐ[k] k)} (h : BialgHom.mapDomain ψ s = BialgHom.mapDomain ψ s')
    {ν : Additive X' →+ ℝ} : HasRealPart ι q π' s ν ↔ HasRealPart ι q π' s' ν := by
  obtain ⟨n, hn, hpow⟩ := MonoidHom.exists_pow_eq_pow_of_finite_image_ker (.id _)
    (BialgHom.mapDomain (A := k) ψ) (Set.toFinite _) h
  exact hasRealPart_iff_of_pow_eq_pow hn hpow

variable [Group X] [CommGroup X'] {π : H →ₐc[k] MonoidAlgebra k X}
  {π' : H' →ₐc[k] MonoidAlgebra k X'} {f : X →* X'} {s : WithConv (H' →ₐ[k] k)}

/-- **Isogenies preserve and reflect real parts.** Let `G' → G` be a homomorphism with finite kernel
on rational points that restricts to `D(X') → D(X)`, given by an injective homomorphism `f : X → X'`
whose cokernel has finite exponent. Then a point of `G'` has real part `ν` exactly when its image in
`G` has real part `ν ∘ f`. -/
theorem hasRealPart_mapDomain_iff (hψ : (MonoidAlgebra.mapDomainBialgHom k f).comp π = π'.comp ψ)
    (hf : Function.Injective f) {e : ℕ} (he : e ≠ 0) (hfe : ∀ y, y ^ e ∈ f.range)
    {ν : Additive X' →+ ℝ} :
    HasRealPart ι q π (BialgHom.mapDomain ψ s) (ν.comp f.toAdditive) ↔ HasRealPart ι q π' s ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map hψ⟩
  obtain ⟨n, hn, t, ht, hν⟩ := (hasRealPart_iff ..).1 h
  obtain ⟨g, hfg, hgf⟩ := MonoidHom.exists_apply_eq_pow_of_injective hf hfe
  -- The point `t ∘ g` of `D(X')` has the same image in `G` as `s ^ (n * e)`.
  let t' : WithConv (MonoidAlgebra k X' →ₐ[k] k) := toConv (point ((charOfPoint t.ofConv).comp g))
  have ht' : BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom k f) t' = t ^ e := by
    refine pointsMulEquiv.injective (MonoidHom.ext fun x ↦ ?_)
    rw [pointsMulEquiv_apply, BialgHom.mapDomain_apply, ofConv_toConv, charOfPoint_comp,
      ofConv_toConv, charOfPoint_point, map_pow, pointsMulEquiv_apply]
    simp [hgf]
  have hs : BialgHom.mapDomain ψ (BialgHom.mapDomain π' t') =
      BialgHom.mapDomain ψ (s ^ (n * e)) := by
    have key := congr(BialgHom.mapDomain (A := k) $hψ t')
    simp only [BialgHom.mapDomain_comp, MonoidHom.comp_apply] at key
    rw [← key, ht', map_pow, map_pow, pow_mul, ht]
  rw [← hasRealPart_pow_iff (mul_ne_zero hn he), ← hasRealPart_iff_of_mapDomain_eq hs]
  convert hasRealPart_mapDomain ι q π' t' using 1
  rw [ofConv_toConv, charOfPoint_point, realPart_comp, ← hν]
  ext x
  simp [hfg, mul_assoc]

/-- **Real parts lift through isogenies.** In the situation of
`TauCeti.DiagonalizableGroup.hasRealPart_mapDomain_iff`, every real part of the image in `G` of a
point `s` of `G'` is `ν' ∘ f` for a real part `ν'` of `s`. -/
theorem HasRealPart.exists_of_mapDomain {ν : Additive X →+ ℝ}
    (h : HasRealPart ι q π (BialgHom.mapDomain ψ s) ν)
    (hψ : (MonoidAlgebra.mapDomainBialgHom k f).comp π = π'.comp ψ)
    (hf : Function.Injective f) {e : ℕ} (he : e ≠ 0) (hfe : ∀ y, y ^ e ∈ f.range) :
    ∃ ν' : Additive X' →+ ℝ, ν'.comp f.toAdditive = ν ∧ HasRealPart ι q π' s ν' := by
  obtain ⟨g, -, hgf⟩ := MonoidHom.exists_apply_eq_pow_of_injective hf hfe
  have hν : ((e : ℝ)⁻¹ • ν.comp g.toAdditive).comp f.toAdditive = ν := by
    ext x
    simp [hgf, he]
  exact ⟨_, hν, (hasRealPart_mapDomain_iff hψ hf he hfe).1 (hν.symm ▸ h)⟩

end TauCeti.DiagonalizableGroup
