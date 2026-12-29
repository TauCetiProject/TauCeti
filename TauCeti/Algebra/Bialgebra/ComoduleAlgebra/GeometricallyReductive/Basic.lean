/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Spectrum.Prime.Basic
import TauCeti.RingTheory.Spectrum.Prime.RingHom

/-!
# The affine quotient by a geometrically reductive group

Let `H` be a geometrically reductive commutative bialgebra over a field `k` and `A` a commutative
`H`-comodule algebra with coinvariants `A₀ = A^{co H}`: an action of the geometrically reductive
affine monoid `G = Spec H` on `X = Spec A`, with affine quotient `π : X → X // G = Spec A₀`. This
file proves the point-set properties of `π` that geometric invariant theory derives from geometric
reductivity. No finiteness, reducedness or irreducibility is assumed, except that `A` is finitely
generated in the statement on algebraically closed points.

Geometric reductivity alone does not give a Reynolds operator, so in general the identities of
ideals that hold for a linearly reductive group hold here only up to radicals. Let `I` and `I'` be
stable ideals of `A` and `J` an ideal of `A₀`.

* If `f : A → B` is an equivariant algebra map and `f a` is invariant, then a positive power of
  `f a` is the image of an invariant (`exists_map_eq_pow_of_mem_coinvariants`). So if `f` is
  surjective, the invariants of `B` are integral over those of `A` (`isIntegral_coinvariantsMap`).
* `(I + I') ∩ A₀` lies in the radical of `I ∩ A₀ + I' ∩ A₀` (`comap_sup_le_radical`).
* `J A ∩ A₀` lies in the radical of `J` (`comap_map_le_radical`), and `(J A + I) ∩ A₀` lies in the
  radical of `J + I ∩ A₀` (`comap_map_sup_le_radical`).

Hence `π` maps the closed stable subset `V(I)` onto the closed subset `V(I ∩ A₀)`, it separates
disjoint closed stable subsets, and it is surjective.

The proof of `comap_map_le_radical` does not follow the usual induction through quotient rings: for
`x = j a` with `j` and `x` invariant, geometric reductivity applied to the comodule morphism
`b ↦ j b` gives `x ^ d = j ^ d g` with `g` invariant, and sums of ideals reduce to this case.

## Main results

In the namespace `TauCeti.Bialgebra.IsGeometricallyReductive`:

* `exists_map_eq_pow_of_mem_coinvariants`: lifting a power of an invariant.
* `isIntegral_coinvariantsMap`: for a surjective equivariant map `A → B`, the invariants of `B` are
  integral over those of `A`.
* `comap_sup_le_radical`, `comap_map_le_radical`, `comap_map_sup_le_radical`: contractions of
  stable ideals.
* `image_comap_zeroLocus`: the image of a closed stable subset is closed.
* `disjoint_image_comap_zeroLocus`: disjoint closed stable subsets have disjoint images.
* `comap_surjective_coinvariants` and `surjective_comp_val_coinvariants`: the quotient map is
  surjective on primes and on algebraically closed points.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Appendix 1.C.
* M. Nagata, *Invariants of a group in an affine ring*, J. Math. Kyoto Univ. 3 (1964).
* C. S. Seshadri, *Geometric reductivity over arbitrary base*, Adv. Math. 26 (1977), Theorem 3.
-/

public section

open scoped TensorProduct
open TauCeti.ComoduleAlgebra

namespace TauCeti.Bialgebra.IsGeometricallyReductive

universe u v w x

variable {k : Type u} [Field k] {H : Type v} [CommSemiring H] [Bialgebra k H]
  (hH : IsGeometricallyReductive k H)
include hH

/-- Let `h : M → A` be a comodule morphism and `f : A → B` an equivariant map of commutative
comodule algebras over a geometrically reductive bialgebra. If `f (h m)` is invariant, then
`(f (h m)) ^ d` is the image under `f` of an invariant for some `d > 0`, and this invariant is the
image of an element of `Symᵈ M` under the algebra map `Sym M → A` that extends `h`. -/
theorem exists_map_lift_eq_pow {M : Type*} [AddCommMonoid M] [Module k M] [Comodule k H M]
    {A : Type w} {B : Type x} [CommSemiring A] [Algebra k A] [ComoduleAlgebra k H A]
    [CommSemiring B] [Algebra k B] [ComoduleAlgebra k H B] (h : Comodule.Hom k H M A)
    (f : A →ₐ[k] B)
    (hf : ∀ a : A, Comodule.coact (R := k) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a))
    {m : M} (hm : f (h m) ∈ coinvariants k H B) :
    ∃ d > 0, ∃ F ∈ SymmetricAlgebra.homogeneousSubmodule k M d,
      SymmetricAlgebra.lift h.toLinearMap F ∈ coinvariants k H A ∧
        f (SymmetricAlgebra.lift h.toLinearMap F) = f (h m) ^ d := by
  obtain ⟨d, hd, F, hF, hFd, hFm⟩ :=
    hH.exists_lift_eq_pow ((f.toComoduleHom hf).comp h) (m := m) (by simpa using hm)
  refine ⟨d, hd, F, hFd, lift_mem_coinvariants h hF, ?_⟩
  have hlift : f.comp (SymmetricAlgebra.lift h.toLinearMap) =
      SymmetricAlgebra.lift ((f.toComoduleHom hf).comp h).toLinearMap :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by simp)
  rw [← AlgHom.comp_apply, hlift, hFm, Comodule.Hom.comp_apply, AlgHom.toComoduleHom_apply]

/-- **Lifting a power of an invariant along an equivariant map.** Let `f : A → B` be an equivariant
map of commutative comodule algebras over a geometrically reductive bialgebra. If `f a` is
invariant, then `(f a) ^ d` is the image of an invariant for some `d > 0`. Over a linearly reductive
bialgebra this holds with `d = 1`
(`TauCeti.Comodule.Hom.exists_fixed_preimage_of_isLinearlyReductive`). -/
theorem exists_map_eq_pow_of_mem_coinvariants {A : Type w} {B : Type x} [CommSemiring A]
    [Algebra k A] [ComoduleAlgebra k H A] [CommSemiring B] [Algebra k B] [ComoduleAlgebra k H B]
    (f : A →ₐ[k] B)
    (hf : ∀ a : A, Comodule.coact (R := k) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a))
    {a : A} (ha : f a ∈ coinvariants k H B) :
    ∃ d > 0, ∃ g ∈ coinvariants k H A, f g = f a ^ d := by
  obtain ⟨d, hd, F, -, hF, h⟩ := hH.exists_map_lift_eq_pow (.id k H A) f hf (m := a)
    (by rwa [Comodule.Hom.id_apply])
  exact ⟨d, hd, _, hF, by rwa [Comodule.Hom.id_apply] at h⟩

/-- **Invariants of a quotient are integral over the invariants.** For a surjective equivariant map
`f : A → B` of commutative comodule algebras over a geometrically reductive bialgebra, the
invariants of `B` are integral over those of `A`. Over a linearly reductive bialgebra the map on
invariants is surjective (`TauCeti.ComoduleAlgebra.coinvariantsMap_surjective`). -/
theorem isIntegral_coinvariantsMap {A : Type w} {B : Type x} [CommRing A] [Algebra k A]
    [ComoduleAlgebra k H A] [CommRing B] [Algebra k B] [ComoduleAlgebra k H B] (f : A →ₐ[k] B)
    (hf : ∀ a : A, Comodule.coact (R := k) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a))
    (hs : Function.Surjective f) : (coinvariantsMap f hf).toRingHom.IsIntegral := fun b ↦ by
  obtain ⟨a, ha⟩ := hs b
  -- A power of `b` is the image of an invariant.
  obtain ⟨d, hd, g, hg, hgd⟩ := hH.exists_map_eq_pow_of_mem_coinvariants f hf
    (a := a) (ha ▸ b.property)
  have h : coinvariantsMap f hf ⟨g, hg⟩ = b ^ d := Subtype.ext (by simp [hgd, ha])
  algebraize [(coinvariantsMap f hf).toRingHom]
  have halg : algebraMap (coinvariants k H A) (coinvariants k H B) =
      (coinvariantsMap f hf).toRingHom := RingHom.algebraMap_toAlgebra _
  have hint : IsIntegral (coinvariants k H A) (b ^ d) := by
    rw [← h, ← RingHom.coe_coe (coinvariantsMap f hf), ← AlgHom.toRingHom_eq_coe, ← halg]
    exact isIntegral_algebraMap
  -- `IsIntegral` is by definition integrality along `algebraMap`.
  rw [← halg]
  exact IsIntegral.of_pow hd hint

variable {A : Type w} [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- **Invariants of a sum of stable ideals.** Over a geometrically reductive bialgebra, an invariant
in the sum of two stable ideals `I` and `I'` has a power in the sum of their ideals of invariants.
Over a linearly reductive bialgebra the invariant itself lies in this sum
(`TauCeti.ComoduleAlgebra.comap_sup_coinvariants`). -/
theorem comap_sup_le_radical {I I' : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := k) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (hI' : ∀ a ∈ I', Comodule.coact (R := k) (C := H) a ∈
      I'.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H)) :
    (I ⊔ I').comap (algebraMap (coinvariants k H A) A) ≤
      (I.comap (algebraMap (coinvariants k H A) A) ⊔
        I'.comap (algebraMap (coinvariants k H A) A)).radical := by
  intro x hx
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (Ideal.mem_comap.1 hx)
  -- The class of `z ∈ I'` modulo `I` is the class of `x`, so it is invariant. A power of it lifts
  -- to an invariant `g` that is a polynomial without constant term in elements of `I'`.
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  let := quotient I hI
  let V := idealSubcomodule I' hI'
  have hq : Ideal.Quotient.mkₐ k I (x : A) = Ideal.Quotient.mkₐ k I z := by
    rw [Subalgebra.algebraMap_apply] at hyz
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← hyz, add_sub_cancel_right]
  obtain ⟨d, hd, F, hFd, hF, hFz⟩ := hH.exists_map_lift_eq_pow V.subtype (Ideal.Quotient.mkₐ k I)
    (quotient_coact_mk I hI) (m := ⟨z, mem_idealSubcomodule.2 hz⟩) (by
      rw [Subcomodule.subtype_apply, ← hq]
      exact map_mem_coinvariants _ (quotient_coact_mk I hI) x.property)
  rw [Subcomodule.subtype_apply, ← hq, ← map_pow, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hFz
  set g : coinvariants k H A := ⟨_, hF⟩
  have hgI' : g ∈ I'.comap (algebraMap (coinvariants k H A) A) := by
    have h := AlgHom.apply_eq_pow_mul_of_forall_ι_eq
      ((Ideal.Quotient.mkₐ k I').comp (SymmetricAlgebra.lift V.subtype.toLinearMap))
      ((Ideal.Quotient.mkₐ k I').comp (SymmetricAlgebra.lift V.subtype.toLinearMap)) 0
      (fun v ↦ by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (mem_idealSubcomodule.1 v.property))
      hFd
    rw [zero_pow hd.ne', zero_mul, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem] at h
    rwa [Ideal.mem_comap, Subalgebra.algebraMap_apply]
  refine ⟨d, ?_⟩
  rw [← sub_sub_cancel g (x ^ d), sub_eq_neg_add]
  exact Submodule.add_mem_sup (neg_mem (Ideal.mem_comap.2 (by simpa [g] using hFz))) hgI'

/-- An invariant multiple of an invariant `j` has a power that is an invariant multiple of `j`. -/
private theorem comap_span_singleton_le_radical (j : coinvariants k H A) :
    ((Ideal.span {j}).map (algebraMap (coinvariants k H A) A)).comap
      (algebraMap (coinvariants k H A) A) ≤ (Ideal.span {j}).radical := by
  intro x hx
  rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hx
  obtain ⟨a, ha⟩ := hx
  -- Multiplication by `j` is a comodule morphism `A → A` that sends `a` to `x`. On `Symᵈ A` its
  -- extension is `j ^ d` times the extension of the identity.
  obtain ⟨d, hd, F, hF, hFd, h⟩ := hH.exists_lift_eq_pow (mulLeftHom (j : A) j.property) (m := a)
    (by rw [mulLeftHom_apply, mul_comm, ← Subalgebra.algebraMap_apply, ha]; exact x.property)
  rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq (SymmetricAlgebra.lift LinearMap.id) _ (j : A)
    (fun b ↦ by simp) hFd] at h
  let g : coinvariants k H A := ⟨_, lift_mem_coinvariants (.id k H A) hF⟩
  have hx : x ^ d = j ^ d * g := Subtype.ext <| by
    rw [Subalgebra.algebraMap_apply] at ha
    simpa [mul_comm _ a, ha, g] using h.symm
  exact ⟨d, Ideal.mem_span_singleton.2 (hx ▸ (dvd_pow_self j hd.ne').mul_right g)⟩

/-- **Extended ideals and invariants.** Over a geometrically reductive bialgebra, if an invariant
lies in the ideal of `A` that an ideal `J` of the invariants generates, then a power of it lies in
`J`. Over a linearly reductive bialgebra the invariant itself lies in `J`
(`TauCeti.ComoduleAlgebra.comap_map_coinvariants`). -/
theorem comap_map_le_radical (J : Ideal (coinvariants k H A)) :
    (J.map (algebraMap (coinvariants k H A) A)).comap (algebraMap (coinvariants k H A) A) ≤
      J.radical := by
  have key (J : Ideal (coinvariants k H A)) (hJ : J.FG) :
      (J.map (algebraMap (coinvariants k H A) A)).comap (algebraMap (coinvariants k H A) A) ≤
        J.radical := by
    induction J, hJ using Submodule.fg_induction with
    | singleton j => exact hH.comap_span_singleton_le_radical j
    | sup J₁ J₂ _ _ h₁ h₂ =>
      rw [Ideal.map_sup]
      refine (hH.comap_sup_le_radical (fun _ ↦ coact_mem_map_includeLeft_map_algebraMap J₁)
        fun _ ↦ coact_mem_map_includeLeft_map_algebraMap J₂).trans ?_
      exact Ideal.radical_le_radical_iff.2 (sup_le (h₁.trans (Ideal.radical_mono le_sup_left))
        (h₂.trans (Ideal.radical_mono le_sup_right)))
  intro x hx
  -- An element of the extended ideal lies in the extension of a finitely generated ideal.
  obtain ⟨J', hJ', hfg, hxJ'⟩ := Ideal.exists_fg_le_map_of_le_map
    (Submodule.fg_span_singleton (x : A)) ((Ideal.span_singleton_le_iff_mem _).2 hx)
  refine Ideal.radical_mono hJ' (key J' hfg (Ideal.mem_comap.2 ?_))
  exact (Ideal.span_singleton_le_iff_mem _).1 hxJ'

/-- **Extended ideals and invariants modulo a stable ideal.** Over a geometrically reductive
bialgebra, for a stable ideal `I` of `A` and an ideal `J` of the invariants, an invariant in
`J A + I` has a power in `J + I ∩ A^{co H}`. Over a linearly reductive bialgebra the invariant
itself lies in this ideal (`TauCeti.ComoduleAlgebra.comap_map_sup_coinvariants`). -/
theorem comap_map_sup_le_radical {I : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := k) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (J : Ideal (coinvariants k H A)) :
    (J.map (algebraMap (coinvariants k H A) A) ⊔ I).comap (algebraMap (coinvariants k H A) A) ≤
      (J ⊔ I.comap (algebraMap (coinvariants k H A) A)).radical :=
  (hH.comap_sup_le_radical (fun _ ↦ coact_mem_map_includeLeft_map_algebraMap J) hI).trans <|
    Ideal.radical_le_radical_iff.2 <| sup_le
      ((hH.comap_map_le_radical J).trans (Ideal.radical_mono le_sup_left))
      (le_sup_right.trans Ideal.le_radical)

/-- **The image of a closed stable subset is closed.** Over a geometrically reductive bialgebra, the
affine quotient morphism `Spec A → Spec A^{co H}` maps the zero locus of a stable ideal `I` onto the
zero locus of `I ∩ A^{co H}`. -/
theorem image_comap_zeroLocus {I : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := k) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H)) :
    PrimeSpectrum.comap (algebraMap (coinvariants k H A) A) ''
        PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (I.comap (algebraMap (coinvariants k H A) A) : Set _) :=
  PrimeSpectrum.image_comap_zeroLocus_eq_of_comap_map_sup_le fun p hp hIp ↦
    (hH.comap_map_sup_le_radical hI p).trans (by rw [sup_eq_left.2 hIp, hp.radical])

/-- **Disjoint closed stable subsets have disjoint images.** Over a geometrically reductive
bialgebra, if the zero loci of two stable ideals of `A` are disjoint, so are their images in the
affine quotient `Spec A^{co H}`. -/
theorem disjoint_image_comap_zeroLocus {I I' : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := k) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (hI' : ∀ a ∈ I', Comodule.coact (R := k) (C := H) a ∈
      I'.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (hII' : Disjoint (PrimeSpectrum.zeroLocus (I : Set A))
      (PrimeSpectrum.zeroLocus (I' : Set A))) :
    Disjoint (PrimeSpectrum.comap (algebraMap (coinvariants k H A) A) ''
        PrimeSpectrum.zeroLocus (I : Set A))
      (PrimeSpectrum.comap (algebraMap (coinvariants k H A) A) ''
        PrimeSpectrum.zeroLocus (I' : Set A)) := by
  rw [hH.image_comap_zeroLocus hI, hH.image_comap_zeroLocus hI',
    PrimeSpectrum.disjoint_zeroLocus_iff_sup_eq_top, ← Ideal.radical_eq_top, eq_top_iff]
  rw [PrimeSpectrum.disjoint_zeroLocus_iff_sup_eq_top] at hII'
  simpa [hII'] using hH.comap_sup_le_radical hI hI'

/-- **The affine quotient by a geometrically reductive group is surjective**: every prime of the
invariants `A^{co H}` is the contraction of a prime of `A`. -/
theorem comap_surjective_coinvariants :
    Function.Surjective (PrimeSpectrum.comap (algebraMap (coinvariants k H A) A)) := fun p ↦
  (PrimeSpectrum.mem_range_comap_iff _).2 <| le_antisymm
    ((hH.comap_map_le_radical _).trans p.isPrime.radical.le) Ideal.le_comap_map

/-- **The affine quotient is surjective on algebraically closed points.** For a finitely generated
comodule algebra `A` over a geometrically reductive bialgebra and an algebraically closed field `K`
over `k`, every `K`-point of the affine quotient `Spec A^{co H}` lifts to a `K`-point of
`Spec A`. -/
theorem surjective_comp_val_coinvariants [Algebra.FiniteType k A] {K : Type*} [Field K]
    [IsAlgClosed K] [Algebra k K] :
    Function.Surjective fun ψ : A →ₐ[k] K ↦ ψ.comp (coinvariants k H A).val :=
  (coinvariants k H A).surjective_comp_val_of_comap_surjective hH.comap_surjective_coinvariants

end TauCeti.Bialgebra.IsGeometricallyReductive
