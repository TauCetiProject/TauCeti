/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AlgClosedResidue
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Lifting
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue

/-!
# Lifting points along a quotient by a torus

Let `K` be the fraction field of a complete discrete valuation ring with algebraically closed
residue field, for instance the completion of the maximal unramified extension of a nonarchimedean
local field. Let `f : G → G'` be a surjective homomorphism of affine groups over `K`, or over a
subfield of `K`, whose scheme-theoretic kernel is a torus. Then `G(K) → G'(K)` is
surjective. The torus is smooth, so a point of `G'(K)` lifts over a finite Galois extension of `K`,
and the obstruction to a lift over `K` is a class in the first Galois cohomology of the torus, which
vanishes by a theorem of Steinberg, for perfect `K`, and of Borel and Springer in general. The case
of tori is `TauCeti.torusCommHopfAlgProperty.exists_eq_inv_mul_mapValue_of_norm_surjective`.
Neither group has to be of finite type, smooth, connected or reductive, and the torus need not be
central or split.
The only property of `K` that is used is the surjectivity of norms, which is the hypothesis of the
first theorem.

The hypothesis on the kernel cannot be dropped. For the finite kernel `μ_n` of `SL_n → PGL_n` with
`n ≥ 2`, a matrix whose determinant is not an `n`-th power in `K` gives a point of `PGL_n(K)` that
does not lift.

## Main results

* `TauCeti.torusCommHopfAlgProperty.mapDomain_surjective_of_norm_surjective`: the surjectivity of
  `G(K) → G'(K)` for a field `K` with surjective norms.
* `TauCeti.torusCommHopfAlgProperty.mapDomain_surjective_of_isAlgClosed_residueField`: the
  surjectivity of `G(K) → G'(K)` for the fraction field `K` of a complete discrete valuation ring
  with algebraically closed residue field.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, Theorem 1.9, for perfect `K`.
* A. Borel and T. A. Springer, *Rationality properties of linear algebraic groups II*, Tôhoku
  Math. J. 20 (1968), 443–497, §8.6, for general `K`.
* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.4 and Chapter III, §2.
-/

public section

namespace TauCeti

universe u

open _root_.TauCeti.CommHopfAlgCat CategoryTheory IsLocalRing

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G G' : _root_.CommHopfAlgCat.{u} k} {f : G' ⟶ G}
  [Algebra.FiniteType k (CommHopfAlgCat.quotient G (kernelHopfIdeal f))]

/-- **Points lift along a quotient by a torus if norms are surjective.** Let `K` be a field such
that, for every finite Galois extension `M/K`, the norm from `M` to every intermediate field is
surjective, and `k` a field with a map to `K`, for instance `K` itself. If `f : G → G'` is a
surjective homomorphism of affine groups over `k` whose kernel is a torus, then
`G(K) → G'(K)` is surjective. -/
theorem torusCommHopfAlgProperty.mapDomain_surjective_of_norm_surjective
    (hT : torusCommHopfAlgProperty k (.of k (CommHopfAlgCat.quotient G (kernelHopfIdeal f))))
    (hf : Function.Injective f.hom)
    (hN : ∀ (M : Type u) [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
      (F : IntermediateField K M), Function.Surjective (Algebra.norm F : M → F)) :
    Function.Surjective (BialgHom.mapDomain (A := K) f.hom) := fun x ↦ by
  -- Points over `K` are points of the scalar extensions to `K`, whose kernel is again a torus.
  let fK := baseChangeMap (K := K) f
  let N := CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := K) G) (kernelHopfIdeal fK)
  let e : CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.quotient G (kernelHopfIdeal f)) ≅ N :=
    quotientBaseChangeIsoOfMapEq (kernelHopfIdeal f) (kernelHopfIdeal fK) (Iso.refl _) <| by
      rw [Iso.refl_hom, hom_id_eq_bialgHom_id, HopfIdeal.map_id,
        baseChangeHopfIdeal_kernelHopfIdeal]
  have : Algebra.FiniteType K N :=
    .of_surjective e.hom.hom.toAlgHom (ConcreteCategory.bijective_of_isIso e.hom).2
  have hTK : torusCommHopfAlgProperty K (.of K N) :=
    (torusCommHopfAlgProperty K).prop_of_iso (ObjectProperty.isoMk _ e) (hT.baseChange K)
  have : Algebra.Smooth K (CommHopfAlgCat.baseChange (K := K) G ⧸ (kernelHopfIdeal fK).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).1 hTK.smooth
  obtain ⟨L, _, _, _, _, y, hy⟩ := fK.exists_isGalois_mapDomain_eq_mapValue
    (fK.faithfullyFlat_of_injective (baseChangeMap_injective f hf))
    (AlgHom.baseChangePointsMulEquiv x)
  obtain ⟨z, hz⟩ := fK.exists_mapDomain_eq_of_forall_exists_eq_inv_mul_mapValue
    (hTK.exists_eq_inv_mul_mapValue_of_norm_surjective hN) hy
  refine ⟨AlgHom.baseChangePointsMulEquiv.symm z, ?_⟩
  rw [← BialgHom.baseChangePointsMulEquiv_symm_mapDomain, MulEquiv.symm_apply_eq, ← hz,
    hom_baseChangeMap]

/-- **Points lift along a quotient by a torus.** Let `K` be the fraction field of a complete
discrete valuation ring `R` with algebraically closed residue field, and `k` a field with a map to
`K`, for instance `K` itself. If `f : G → G'` is a surjective homomorphism of affine groups over `k`
whose kernel is a torus, then `G(K) → G'(K)` is surjective. -/
theorem torusCommHopfAlgProperty.mapDomain_surjective_of_isAlgClosed_residueField
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)] [Algebra R K]
    [IsFractionRing R K]
    (hT : torusCommHopfAlgProperty k (.of k (CommHopfAlgCat.quotient G (kernelHopfIdeal f))))
    (hf : Function.Injective f.hom) :
    Function.Surjective (BialgHom.mapDomain (A := K) f.hom) :=
  hT.mapDomain_surjective_of_norm_surjective hf fun M _ _ _ _ F ↦
    norm_surjective_of_isAlgClosed_residueField_of_tower R K F M

end TauCeti
