/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.LinearlyReductive
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Reynolds
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.Spectrum.Prime.Basic

/-!
# Stable ideals and the affine quotient by a linearly reductive group

Let `H` be a linearly reductive bialgebra over a field `k` and `A` a commutative `H`-comodule
algebra: for commutative `H`, an action of the linearly reductive affine group `G = Spec H` on the
affine scheme `X = Spec A`. An ideal `I` of `A` is *stable* when the coaction maps it into
`I ⊗ H`; it cuts out a closed `G`-stable subscheme `V(I)` of `X`. This file proves the
point-set properties of the affine quotient morphism `π : X → X // G = Spec A^{co H}` that
geometric invariant theory derives from the Reynolds operator.

The Reynolds operator `R : A → A`, the projection onto the invariants, preserves every stable
ideal (`TauCeti.Coalgebra.IsLinearlyReductive.reynolds_mem_of_coact_mem`) and is linear over the
invariants. Consequently forming invariants commutes with sums of stable ideals:
`(I + I') ∩ A^{co H} = I ∩ A^{co H} + I' ∩ A^{co H}`
(`TauCeti.ComoduleAlgebra.comap_sup_coinvariants`), and for an ideal `J` of the invariants,
`(J A + I) ∩ A^{co H} = J + I ∩ A^{co H}`
(`TauCeti.ComoduleAlgebra.comap_map_sup_coinvariants`), which for `I = 0` is
`TauCeti.ComoduleAlgebra.comap_map_coinvariants`.

Geometrically:

* every prime of `A^{co H}` containing `I ∩ A^{co H}` lies under a prime of `A` containing `I`
  (`TauCeti.ComoduleAlgebra.exists_isPrime_le_comap_eq`), so the image under `π` of the closed
  stable subset `V(I)` is the closed subset `V(I ∩ A^{co H})`
  (`TauCeti.ComoduleAlgebra.image_comap_zeroLocus_eq_zeroLocus_comap`);
* disjoint closed stable subsets have disjoint images
  (`TauCeti.ComoduleAlgebra.disjoint_image_comap_zeroLocus`);
* `π` is surjective on prime spectra (`TauCeti.ComoduleAlgebra.comap_surjective_coinvariants`)
  and, when `A` is finitely generated over `k`, on points with values in every algebraically
  closed field (`TauCeti.ComoduleAlgebra.surjective_comp_val_coinvariants`).

## Main results

* `TauCeti.Coalgebra.IsLinearlyReductive.reynolds_mem_of_coact_mem`: the Reynolds operator
  preserves stable ideals.
* `TauCeti.ComoduleAlgebra.comap_sup_coinvariants`: invariants of a sum of stable ideals.
* `TauCeti.ComoduleAlgebra.image_comap_zeroLocus_eq_zeroLocus_comap`: the quotient image of a
  closed stable subset.
* `TauCeti.ComoduleAlgebra.disjoint_image_comap_zeroLocus`: separation of disjoint closed stable
  subsets.
* `TauCeti.ComoduleAlgebra.surjective_comp_val_coinvariants`: surjectivity of the quotient on
  algebraically closed points.
* `TauCeti.ComoduleAlgebra.coact_mem_map_includeLeft_ker`: over any commutative ring, the kernel
  of an equivariant algebra map is a stable ideal if `H` is flat.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 1, §2, Theorem 1.1 and Corollary 1.2.
* S. Mukai, *An Introduction to Invariants and Moduli*, Cambridge University Press (2003), §5.1.
* C. S. Seshadri, *Geometric reductivity over arbitrary base*, Adv. Math. 26 (1977), Theorem 3.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

variable {k : Type u} [Field k] {H : Type v} {A : Type w} [CommRing A] [Algebra k A]

section Ring

variable [Ring H] [Bialgebra k H] [ComoduleAlgebra k H A]

namespace Coalgebra.IsLinearlyReductive

variable (hH : IsLinearlyReductive.{u, v, u} k H)

/-- **The Reynolds operator preserves stable ideals**: if the coaction maps an ideal `I` of a
comodule algebra into `I ⊗ H`, then the Reynolds operator maps `I` into itself. -/
theorem reynolds_mem_of_coact_mem {I : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := k) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H)) {a : A} (ha : a ∈ I) :
    hH.reynolds A a ∈ I :=
  hH.reynolds_mem (ComoduleAlgebra.idealSubcomodule I hI) ha

end Coalgebra.IsLinearlyReductive

namespace ComoduleAlgebra

variable (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H)
include hH

/-- **Invariants of a sum of stable ideals.** Over a linearly reductive bialgebra, the invariants
of a sum of two stable ideals are the sum of their invariants:
`(I + I') ∩ A^{co H} = I ∩ A^{co H} + I' ∩ A^{co H}`. -/
theorem comap_sup_coinvariants {I I' : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := k) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (hI' : ∀ a ∈ I', Comodule.coact (R := k) (C := H) a ∈
      I'.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H)) :
    (I ⊔ I').comap (algebraMap (coinvariants k H A) A) =
      I.comap (algebraMap (coinvariants k H A) A) ⊔
        I'.comap (algebraMap (coinvariants k H A) A) := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (Ideal.comap_mono le_sup_left)
    (Ideal.comap_mono le_sup_right))
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (Ideal.mem_comap.1 hx)
  -- Apply the Reynolds operator to `x = y + z`: both summands become invariant and stay in
  -- their ideals.
  have hx : (x : A) = hH.reynolds A y + hH.reynolds A z := by
    rw [← map_add, hyz]
    exact (hH.reynolds_apply_of_mem_coinvariants x.property).symm
  have hxsum : x = ⟨hH.reynolds A y, hH.reynolds_mem_coinvariants y⟩ +
      ⟨hH.reynolds A z, hH.reynolds_mem_coinvariants z⟩ := Subtype.ext hx
  rw [hxsum]
  exact Submodule.add_mem_sup (Ideal.mem_comap.2 (hH.reynolds_mem_of_coact_mem hI hy))
    (Ideal.mem_comap.2 (hH.reynolds_mem_of_coact_mem hI' hz))

/-- **Ideal contraction modulo a stable ideal.** Over a linearly reductive bialgebra, for a stable
ideal `I` of `A` and an ideal `J` of the invariants, `(J A + I) ∩ A^{co H} = J + I ∩ A^{co H}`.
For `I = 0` this is `TauCeti.ComoduleAlgebra.comap_map_coinvariants`. -/
theorem comap_map_sup_coinvariants {I : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := k) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (J : Ideal (coinvariants k H A)) :
    (J.map (algebraMap (coinvariants k H A) A) ⊔ I).comap (algebraMap (coinvariants k H A) A) =
      J ⊔ I.comap (algebraMap (coinvariants k H A) A) := by
  rw [comap_sup_coinvariants hH (fun _ ↦ coact_mem_map_includeLeft_map_algebraMap J) hI,
    comap_map_coinvariants hH]

/-- **Lying over for closed stable subsets.** Over a linearly reductive bialgebra, every prime `p`
of the invariants containing `I ∩ A^{co H}`, for a stable ideal `I`, is the contraction of a prime
of `A` containing `I`. -/
theorem exists_isPrime_le_comap_eq {I : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := k) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (p : Ideal (coinvariants k H A)) [p.IsPrime]
    (hp : I.comap (algebraMap (coinvariants k H A) A) ≤ p) :
    ∃ q : Ideal A, q.IsPrime ∧ I ≤ q ∧ q.comap (algebraMap (coinvariants k H A) A) = p := by
  let f : coinvariants k H A →+* A ⧸ I :=
    (Ideal.Quotient.mk I).comp (algebraMap (coinvariants k H A) A)
  -- `p` is contracted from `A ⧸ I`: its extension contracts to `p + I ∩ A^{co H} = p`.
  have hf : (p.map f).comap f = p := by
    rw [← Ideal.map_map, ← Ideal.comap_comap, Ideal.comap_map_of_surjective' _
      Ideal.Quotient.mk_surjective, Ideal.mk_ker, comap_map_sup_coinvariants hH hI,
      sup_eq_left.2 hp]
  obtain ⟨Q, hQ, hQp⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime p).1 hf
  refine ⟨Q.comap (Ideal.Quotient.mk I), hQ.comap _, fun a ha ↦ ?_, ?_⟩
  · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact Q.zero_mem
  · rw [Ideal.comap_comap]
    exact hQp

/-- **The image of a closed stable subset is closed.** Over a linearly reductive bialgebra, the
affine quotient morphism `Spec A → Spec A^{co H}` maps the zero locus of a stable ideal `I` onto
the zero locus of its invariants `I ∩ A^{co H}`. -/
theorem image_comap_zeroLocus_eq_zeroLocus_comap {I : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := k) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H)) :
    PrimeSpectrum.comap (algebraMap (coinvariants k H A) A) ''
        PrimeSpectrum.zeroLocus (I : Set A) =
      PrimeSpectrum.zeroLocus (I.comap (algebraMap (coinvariants k H A) A) : Set _) := by
  ext p
  simp only [Set.mem_image, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact Ideal.comap_mono hq
  · obtain ⟨q, hq, hIq, hqp⟩ := exists_isPrime_le_comap_eq hH hI p.asIdeal hp
    exact ⟨⟨q, hq⟩, hIq, PrimeSpectrum.ext hqp⟩

/-- **Disjoint closed stable subsets have disjoint images.** Over a linearly reductive bialgebra,
if the zero loci of two stable ideals of `A` are disjoint, so are their images in the affine
quotient `Spec A^{co H}`. -/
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
  rw [image_comap_zeroLocus_eq_zeroLocus_comap hH hI,
    image_comap_zeroLocus_eq_zeroLocus_comap hH hI',
    PrimeSpectrum.disjoint_zeroLocus_iff_sup_eq_top, ← comap_sup_coinvariants hH hI hI',
    (PrimeSpectrum.disjoint_zeroLocus_iff_sup_eq_top _ _).1 hII', Ideal.comap_top]

end ComoduleAlgebra

end Ring

section Semiring

variable [Semiring H] [Bialgebra k H] [ComoduleAlgebra k H A]

namespace ComoduleAlgebra

variable (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H)
include hH

/-- **The affine quotient by a linearly reductive group is surjective**: every prime of the
invariants `A^{co H}` is the contraction of a prime of `A`. -/
theorem comap_surjective_coinvariants :
    Function.Surjective (PrimeSpectrum.comap (algebraMap (coinvariants k H A) A)) := fun p ↦
  (PrimeSpectrum.mem_range_comap_iff _).2 (comap_map_coinvariants hH p.asIdeal)

/-- **The affine quotient is surjective on algebraically closed points.** For a finitely generated
comodule algebra `A` over a linearly reductive bialgebra and an algebraically closed field `K`
over `k`, every `K`-point of the affine quotient `Spec A^{co H}` lifts to a `K`-point of
`Spec A`. -/
theorem surjective_comp_val_coinvariants [Algebra.FiniteType k A] {K : Type*} [Field K]
    [IsAlgClosed K] [Algebra k K] :
    Function.Surjective fun ψ : A →ₐ[k] K ↦ ψ.comp (coinvariants k H A).val := by
  have : Algebra.FiniteType (coinvariants k H A) A :=
    .of_restrictScalars_finiteType k (coinvariants k H A) A
  have hval : (coinvariants k H A).val.toRingHom = algebraMap (coinvariants k H A) A := by
    rw [AlgHom.toRingHom_eq_coe, Subalgebra.algebraMap_eq, Algebra.algebraMap_self,
      RingHom.id_comp]
  refine AlgHom.surjective_comp_right_of_comap_surjective _ ?_ ?_
  · rw [AlgHom.FiniteType, hval]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  · rw [hval]
    exact comap_surjective_coinvariants hH

end ComoduleAlgebra

end Semiring

section Kernel

namespace ComoduleAlgebra

variable {R H A B : Type*} [CommRing R] [Ring H] [Bialgebra R H] [Module.Flat R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A] [Ring B] [Algebra R B] [Comodule R H B]

/-- **The kernel of an equivariant algebra map is a stable ideal**, for a flat bialgebra `H` over a
commutative ring. -/
theorem coact_mem_map_includeLeft_ker (f : A →ₐ[R] B)
    (hf : ∀ a : A, Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    {a : A} (ha : a ∈ RingHom.ker (f : A →+* B)) :
    Comodule.coact (R := R) (C := H) a ∈
      (RingHom.ker (f : A →+* B)).map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  let g : Comodule.Hom R H A B :=
    { f.toLinearMap with map_coact := LinearMap.ext fun a ↦ (hf a).symm }
  have hg : (Comodule.Hom.ker g).toSubmodule = (RingHom.ker (f : A →+* B)).restrictScalars R := by
    rw [Comodule.Hom.ker_toSubmodule]
    ext b
    simp [g]
  have h := (Comodule.Hom.ker g).coact_mem' (m := a) (Comodule.Hom.mem_ker.2 ha)
  have h' := Ideal.map_includeLeft_eq (R := R) (B := H) (RingHom.ker (f : A →+* B))
  rw [← hg] at h'
  exact h'.ge h

end ComoduleAlgebra

end Kernel

end TauCeti
