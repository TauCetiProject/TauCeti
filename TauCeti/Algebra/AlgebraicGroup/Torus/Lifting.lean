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
local field. Let `f : G → G'` be a surjective homomorphism of affine groups of finite type over `K`
whose scheme-theoretic kernel is a torus. Then `G(K) → G'(K)` is surjective. The torus is smooth, so
a point of `G'(K)` lifts over a finite Galois extension of `K`, and the obstruction to a lift over
`K` is a class in the first Galois cohomology of the torus, which vanishes by Steinberg's theorem.
Neither group has to be smooth, connected or reductive, and the torus need not be central or split.
The only property of `K` that is used is the surjectivity of norms, which is the hypothesis of the
first theorem.

The hypothesis on the kernel cannot be dropped. For the finite kernel `μ_n` of `SL_n → PGL_n` with
`n ≥ 2`, a matrix whose determinant is not an `n`-th power in `K` gives a point of `PGL_n(K)` that
does not lift.

## Main results

* `TauCeti.torusCommHopfAlgProperty.mapDomain_surjective_of_norm_surjective`: the surjectivity of
  `G(K) → G'(K)` over a field `K` with surjective norms.
* `TauCeti.torusCommHopfAlgProperty.mapDomain_surjective_of_isAlgClosed_residueField`: the
  surjectivity of `G(K) → G'(K)` for groups over `K`.
* `TauCeti.torusCommHopfAlgProperty.mapDomain_surjective_of_isAlgClosed_residueField_of_algebra`:
  the same for groups over a subfield of `K`.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, Theorem 1.9.
* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.4 and Chapter III, §2.
-/

public section

namespace TauCeti

universe u

open _root_.TauCeti.CommHopfAlgCat IsLocalRing

variable {K : Type u} [Field K]

/-- **Points lift along a quotient by a torus if norms are surjective.** Let `K` be a field such
that, for every finite Galois extension `M/K`, the norm from `M` to every intermediate field is
surjective. If `f : G → G'` is a surjective homomorphism of affine groups of finite type over `K`
whose kernel is a torus, then `G(K) → G'(K)` is surjective. -/
theorem torusCommHopfAlgProperty.mapDomain_surjective_of_norm_surjective
    {G : FiniteTypeCommHopfAlgCat.{u, u} K} {G' : _root_.CommHopfAlgCat.{u} K} {f : G' ⟶ G.obj}
    (hT : torusCommHopfAlgProperty K (.quotient G (kernelHopfIdeal f)))
    (hf : Function.Injective f.hom)
    (hN : ∀ (M : Type u) [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
      (F : IntermediateField K M), Function.Surjective (Algebra.norm F : M → F)) :
    Function.Surjective (BialgHom.mapDomain (A := K) f.hom) := fun x ↦ by
  have : Algebra.Smooth K (G.obj ⧸ (kernelHopfIdeal f).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).1 hT.smooth
  obtain ⟨L, _, _, _, _, y, hy⟩ := exists_isGalois_mapDomain_eq_mapValue f
    (f.faithfullyFlat_of_injective hf) x
  exact exists_mapDomain_eq_of_forall_exists_eq_inv_mul_mapValue f
    (hT.exists_eq_inv_mul_mapValue_of_norm_surjective hN) hy

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)] [Algebra R K]
  [IsFractionRing R K]

include R in
/-- **Points lift along a quotient by a torus.** Let `K` be the fraction field of a complete
discrete valuation ring `R` with algebraically closed residue field. If `f : G → G'` is a surjective
homomorphism of affine groups of finite type over `K` whose kernel is a torus, then `G(K) → G'(K)`
is surjective. -/
theorem torusCommHopfAlgProperty.mapDomain_surjective_of_isAlgClosed_residueField
    {G : FiniteTypeCommHopfAlgCat.{u, u} K} {G' : _root_.CommHopfAlgCat.{u} K} {f : G' ⟶ G.obj}
    (hT : torusCommHopfAlgProperty K (.quotient G (kernelHopfIdeal f)))
    (hf : Function.Injective f.hom) :
    Function.Surjective (BialgHom.mapDomain (A := K) f.hom) :=
  hT.mapDomain_surjective_of_norm_surjective hf fun M _ _ _ _ F ↦
    norm_surjective_of_isAlgClosed_residueField_of_tower R K F M

include R in
/-- **Points lift along a quotient by a torus**, for groups over a subfield. Let `K` be the fraction
field of a complete discrete valuation ring `R` with algebraically closed residue field, and `k` a
field with a map to `K`. If `f : G → G'` is a surjective homomorphism of affine groups of finite
type over `k` whose kernel is a torus, then `G(K) → G'(K)` is surjective. -/
theorem torusCommHopfAlgProperty.mapDomain_surjective_of_isAlgClosed_residueField_of_algebra
    {k : Type u} [Field k] [Algebra k K]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} {G' : _root_.CommHopfAlgCat.{u} k} {f : G' ⟶ G.obj}
    (hT : torusCommHopfAlgProperty k (.quotient G (kernelHopfIdeal f)))
    (hf : Function.Injective f.hom) :
    Function.Surjective (BialgHom.mapDomain (A := K) f.hom) := by
  have hTK := hT.quotient_baseChangeHopfIdeal K
  rw [baseChangeHopfIdeal_kernelHopfIdeal] at hTK
  refine fun x ↦ ?_
  obtain ⟨y, hy⟩ := hTK.mapDomain_surjective_of_isAlgClosed_residueField R
    (baseChangeMap_injective f hf) (AlgHom.baseChangePointsMulEquiv x)
  refine ⟨AlgHom.baseChangePointsMulEquiv.symm y, ?_⟩
  rw [← BialgHom.baseChangePointsMulEquiv_symm_mapDomain, MulEquiv.symm_apply_eq, ← hy,
    hom_baseChangeMap]

end TauCeti
