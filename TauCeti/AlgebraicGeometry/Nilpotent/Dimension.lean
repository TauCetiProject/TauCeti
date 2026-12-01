/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Orbit
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.WeightedDiagram
public import TauCeti.Algebra.Lie.Killing.Regular
public import TauCeti.Algebra.Lie.Sl2.RegularNilpotent
public import TauCeti.AlgebraicGeometry.Nilpotent.AdjointQuotient
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.Algebra.AlgebraicGroup.Connected.Domain
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Irreducibility and dimension of the nilpotent cone

Let `G = Spec H` be a connected affine algebraic group of finite type over an algebraically closed
field `k` of characteristic zero whose Lie algebra `𝔤` has nondegenerate Killing form. This file
proves that the nilpotent cone `𝒩 = Spec (Sym(𝔤*) ⧸ nilpotentConeIdeal k H)` is irreducible of
dimension `dim 𝔤 - rank 𝔤`, equal to the dimension of the regular nilpotent adjoint orbit, and that
the regular nilpotent orbit embeds as a dense open subset of `𝒩`.

## Proof outline

1. **Affine chart comparison (`TauCeti.Comodule.projectiveOrbitMap_mk_one_eq_specMap_comp`)**:
   the standard affine chart `{t ≠ 0}` of `P(𝔤 × k)` is isomorphic to `Spec (Sym(𝔤*))` via
   `SymmetricAlgebra.awaySndEquiv`, and under this identification the affine orbit morphism
   `Spec H ⟶ Spec (Sym(𝔤*))` dual to `Comodule.orbitCoordinates e₀` agrees with
   `Comodule.projectiveOrbitMap (e₀, 1)`
   (`TauCeti.Comodule.projectiveOrbitMap_SpecMap_eq_awayLift`).
2. **Dense regular nilpotent orbit (`TauCeti.radical_nilpotentConeIdeal_eq_ker_orbitCoordinates`)**:
   taking a regular nilpotent element `e₀ ∈ 𝔤` furnished by
   `TauCeti.exists_isNilpotent_ad_isCentralizerRegular` (built from
   `TauCeti.exists_mem_positiveNilradical_isCentralizerRegular`), every generator of
   `nilpotentConeIdeal k H` vanishes at `e₀`, and invariance under `G` propagates that vanishing
   along the orbit of `e₀`, giving `nilpotentConeIdeal k H ⊆ ker (orbitCoordinates e₀)`
   (`TauCeti.nilpotentConeIdeal_le_ker_orbitCoordinates`). Conversely, every regular nilpotent
   element lies in `G(k) · e₀` (`Comodule.VectorOrbit.mk_eq_mk_of_isCentralizerRegular`), and the
   regular nilpotent elements are Zariski dense among all nilpotent elements
   (`TauCeti.lift_eval_eq_zero_of_forall_isCentralizerRegular`). By Hilbert's Nullstellensatz,
   `(nilpotentConeIdeal k H).radical = RingHom.ker (orbitCoordinates e₀)`.
3. **Irreducibility, open dense orbit, and dimension**: since `Spec H` is irreducible (by
   connectedness of `G`) and `H` is reduced in characteristic zero, `H` is a domain
   (`TauCeti.HopfAlgebra.isDomain_of_connectedSpace`), so the radical of `nilpotentConeIdeal k H`
   is prime and `nilpotentCone k H` is irreducible. Because the affine orbit image
   `Set.range (comap (orbitCoordinates e₀))` is locally closed and has closure equal to the
   nilpotent cone, it pulls back along `nilpotentConeι k H` to a dense open subset of
   `nilpotentCone k H`, and the Krull dimension of `nilpotentCone k H` equals the dimension of
   `Set.range (projectiveOrbitMap (e₀, 1))`, namely `finrank k (range (ad e₀)) = dim 𝔤 - rank 𝔤`
   (`TauCeti.topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad`).

## Main declarations

* `TauCeti.radical_nilpotentConeIdeal_eq_ker_orbitCoordinates`: for a regular nilpotent `e₀`,
  `(nilpotentConeIdeal k H).radical = RingHom.ker (Comodule.orbitCoordinates e₀)`.
* `TauCeti.isPrime_radical_nilpotentConeIdeal` and `TauCeti.instIrreducibleSpaceNilpotentCone`:
  irreducibility of the nilpotent cone.
* `TauCeti.isOpen_preimage_nilpotentConeι_range_orbitCoordinates` and
  `TauCeti.dense_preimage_nilpotentConeι_range_orbitCoordinates`: the regular nilpotent orbit is
  open and dense in `nilpotentCone k H`.
* `TauCeti.topologicalKrullDim_nilpotentCone_eq_topologicalKrullDim_range_projectiveOrbitMap_mk_one`
  : `dim 𝒩 = dim (G · e₀)`.
* `TauCeti.ringKrullDim_quotient_nilpotentConeIdeal` and
  `TauCeti.topologicalKrullDim_nilpotentCone`: `dim 𝒩 = dim 𝔤 - rank 𝔤`.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. 85 (1963),
  327–404, Theorem 0.1 and §3.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §4.1.
* J. E. Humphreys, *Conjugacy Classes in Semisimple Algebraic Groups*, §6.2.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

universe u

section NilpotentConeDimension

attribute [local instance] Derivation.adjointComodule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "P" => _root_.SymmetricAlgebra k (Module.Dual k 𝔤)

section Connected

variable [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]

/-- **Dense regular nilpotent orbit.** For a connected finite-type affine group over an
algebraically closed field of characteristic zero with Killing Lie algebra `𝔤`, the radical of
the nilpotent cone ideal equals the kernel of the orbit coordinate map of any regular nilpotent
element `e₀`. -/
theorem radical_nilpotentConeIdeal_eq_ker_orbitCoordinates {e₀ : 𝔤}
    (he₀ : IsNilpotent (LieAlgebra.ad k 𝔤 e₀)) (hreg : LieAlgebra.IsCentralizerRegular k e₀) :
    (nilpotentConeIdeal k H).radical =
      RingHom.ker (Comodule.orbitCoordinates (R := k) (H := H) e₀) := by
  have : IsDomain H := TauCeti.HopfAlgebra.isDomain_of_connectedSpace k H
  have hprime : (RingHom.ker (Comodule.orbitCoordinates (R := k) (H := H) e₀)).IsPrime :=
    RingHom.ker_isPrime _
  refine le_antisymm
    ((hprime.radical_le_iff).mpr (nilpotentConeIdeal_le_ker_orbitCoordinates he₀)) fun p hp ↦ ?_
  -- Every regular nilpotent `y` lies in `G(k) · e₀`, so `p` vanishes at every regular nilpotent.
  have hreg_zero : ∀ y : 𝔤, IsNilpotent (LieAlgebra.ad k 𝔤 y) →
      LieAlgebra.IsCentralizerRegular k y →
      _root_.SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 y) p = 0 := by
    intro y hy hregy
    obtain ⟨g, rfl⟩ := (Comodule.VectorOrbit.mk_eq_mk_iff (k := k) (H := H)).mp
      (Comodule.VectorOrbit.mk_eq_mk_of_isCentralizerRegular (k := k) (H := H) he₀ hy hreg hregy)
    rw [← Comodule.comp_orbitCoordinates, AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  -- By density of regular nilpotents, `p` vanishes at every `ad`-nilpotent element of `𝔤`.
  have hnilp_zero : ∀ x : 𝔤, IsNilpotent (LieAlgebra.ad k 𝔤 x) →
      _root_.SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) p = 0 :=
    fun x hx ↦ lift_eval_eq_zero_of_forall_isCentralizerRegular hreg_zero hx
  -- Hilbert's Nullstellensatz in a basis of `𝔤` places `p` in the radical.
  let b := Module.finBasis k 𝔤
  let e : P ≃ₐ[k] MvPolynomial (Fin (Module.finrank k 𝔤)) k :=
    _root_.SymmetricAlgebra.equivMvPolynomial b.dualBasis
  have hmem : e p ∈ ((nilpotentConeIdeal k H).map e.toRingHom).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro v hv
    let x : 𝔤 := b.equivFun.symm v
    have hvx : b.equivFun x = v := b.equivFun.apply_symm_apply v
    have hx_nilp : IsNilpotent (LieAlgebra.ad k 𝔤 x) := by
      refine isNilpotent_ad_of_nilpotentConeIdeal_le_ker_lift_eval
        (H := FiniteTypeCommHopfAlgCat.of k H) fun q hq ↦ ?_
      rw [RingHom.mem_ker, b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis, hvx,
        ← MvPolynomial.aeval_eq_eval]
      exact hv (e q) (Ideal.mem_map_of_mem e.toRingHom hq)
    rw [MvPolynomial.aeval_eq_eval, ← hvx,
      ← b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis]
    exact hnilp_zero x hx_nilp
  have hmap_rad :
      ((nilpotentConeIdeal k H).map e.toRingEquiv.toRingHom).radical =
        (nilpotentConeIdeal k H).radical.map e.toRingEquiv.toRingHom := by
    refine (Ideal.map_radical_of_surjective (f := e.toRingEquiv.toRingHom) e.surjective ?_).symm
    rw [(RingHom.injective_iff_ker_eq_bot e.toRingEquiv.toRingHom).mp e.injective]
    exact bot_le
  rw [hmap_rad] at hmem
  exact (Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)).mp hmem

/-- **The radical of the nilpotent cone ideal is prime.** -/
theorem isPrime_radical_nilpotentConeIdeal :
    (nilpotentConeIdeal k H).radical.IsPrime := by
  have : IsDomain H := TauCeti.HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨e₀, he₀, hreg⟩ := exists_isNilpotent_ad_isCentralizerRegular k 𝔤
  rw [radical_nilpotentConeIdeal_eq_ker_orbitCoordinates he₀ hreg]
  exact RingHom.ker_isPrime _

/-- **Irreducibility of the nilpotent cone.** For a connected affine group of finite type over an
algebraically closed field of characteristic zero with Killing Lie algebra, the nilpotent cone is
an irreducible topological space. -/
instance instIrreducibleSpaceNilpotentCone : IrreducibleSpace (nilpotentCone k H) := by
  let _ : IrreducibleSpace (PrimeSpectrum.zeroLocus (nilpotentConeIdeal k H : Set P)) :=
    isIrreducible_iff_irreducibleSpace.mp
      ((PrimeSpectrum.isIrreducible_zeroLocus_iff (nilpotentConeIdeal k H)).mpr
        (isPrime_radical_nilpotentConeIdeal (k := k) (H := H)))
  have hirr : IrreducibleSpace (PrimeSpectrum (P ⧸ nilpotentConeIdeal k H)) :=
    (PrimeSpectrum.quotientHomeomorphZeroLocus (nilpotentConeIdeal k H)).irreducibleSpace_iff.mpr
      inferInstance
  exact hirr

/-- Identifying `nilpotentCone k H` with the closure of the regular nilpotent affine orbit. -/
private noncomputable def nilpotentConeHomeomorphClosureOrbit {e₀ : 𝔤}
    (he₀ : IsNilpotent (LieAlgebra.ad k 𝔤 e₀)) (hreg : LieAlgebra.IsCentralizerRegular k e₀) :
    nilpotentCone k H ≃ₜ
      closure (Set.range (PrimeSpectrum.comap
        (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom)) :=
  have hrad :
      (nilpotentConeIdeal k H).radical =
        RingHom.ker (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom :=
    (radical_nilpotentConeIdeal_eq_ker_orbitCoordinates he₀ hreg).trans
      (Ideal.ext fun _ ↦ Iff.rfl)
  have hcl :
      closure (Set.range (PrimeSpectrum.comap
          (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom)) =
        PrimeSpectrum.zeroLocus (nilpotentConeIdeal k H : Set P) := by
    rw [PrimeSpectrum.closure_range_comap, ← hrad, PrimeSpectrum.zeroLocus_radical]
  (PrimeSpectrum.quotientHomeomorphZeroLocus (nilpotentConeIdeal k H)).trans
    (Homeomorph.setCongr hcl.symm)

/-- Pulling back the affine orbit image of a regular nilpotent `e₀` along `nilpotentConeι k H`
equals its preimage under `nilpotentConeHomeomorphClosureOrbit`. -/
private theorem preimage_nilpotentConeι_range_orbitCoordinates {e₀ : 𝔤}
    (he₀ : IsNilpotent (LieAlgebra.ad k 𝔤 e₀)) (hreg : LieAlgebra.IsCentralizerRegular k e₀) :
    (nilpotentConeι k H).base ⁻¹'
        Set.range ((Spec.map (CommRingCat.ofHom
            (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom) ≫
          (lieAlgebraSchemeIso k H).inv).base) =
      (nilpotentConeHomeomorphClosureOrbit he₀ hreg ⁻¹'
        ((Subtype.val : closure (Set.range (PrimeSpectrum.comap
            (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom)) →
            PrimeSpectrum P) ⁻¹'
          Set.range (PrimeSpectrum.comap
            (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom))) := by
  have hinv_inj : Function.Injective (lieAlgebraSchemeIso k H).inv.base := fun a b h ↦ by
    have h' := congrArg (lieAlgebraSchemeIso k H).hom.base h
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Iso.inv_hom_id] at h'
    exact h'
  have hcoe (x : nilpotentCone k H) :
      (nilpotentConeHomeomorphClosureOrbit he₀ hreg x : PrimeSpectrum P) =
        PrimeSpectrum.comap (Ideal.Quotient.mk (nilpotentConeIdeal k H)) x := by
    rw [← PrimeSpectrum.quotientHomeomorphZeroLocus_apply_coe (nilpotentConeIdeal k H) x]
    rfl
  ext x
  simp only [Set.mem_preimage, Set.mem_range, nilpotentConeι_eq, Scheme.Hom.comp_apply,
    Spec.map_apply, CommRingCat.hom_ofHom]
  rw [hcoe x]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hinv_inj hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg (lieAlgebraSchemeIso k H).inv.base hy⟩

/-- **The regular nilpotent orbit is open in the nilpotent cone.** For a connected affine group of
finite type over an algebraically closed field of characteristic zero with Killing Lie algebra, the
preimage of the affine orbit of a regular nilpotent `e₀` under `nilpotentConeι k H` is open in
`nilpotentCone k H`. -/
theorem isOpen_preimage_nilpotentConeι_range_orbitCoordinates {e₀ : 𝔤}
    (he₀ : IsNilpotent (LieAlgebra.ad k 𝔤 e₀)) (hreg : LieAlgebra.IsCentralizerRegular k e₀) :
    IsOpen ((nilpotentConeι k H).base ⁻¹'
      Set.range ((Spec.map (CommRingCat.ofHom
          (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom) ≫
        (lieAlgebraSchemeIso k H).inv).base)) := by
  have hlc : IsLocallyClosed (Set.range (PrimeSpectrum.comap
      (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom)) :=
    Comodule.isLocallyClosed_range_comap_orbitCoordinates (k := k) (H := H) e₀
  rw [preimage_nilpotentConeι_range_orbitCoordinates he₀ hreg]
  exact hlc.isOpen_preimage_val_closure.preimage
    (nilpotentConeHomeomorphClosureOrbit he₀ hreg).continuous

/-- **The regular nilpotent orbit is dense in the nilpotent cone.** For a connected affine group of
finite type over an algebraically closed field of characteristic zero with Killing Lie algebra, the
preimage of the affine orbit of a regular nilpotent `e₀` under `nilpotentConeι k H` is dense in
`nilpotentCone k H`. -/
theorem dense_preimage_nilpotentConeι_range_orbitCoordinates {e₀ : 𝔤}
    (he₀ : IsNilpotent (LieAlgebra.ad k 𝔤 e₀)) (hreg : LieAlgebra.IsCentralizerRegular k e₀) :
    Dense ((nilpotentConeι k H).base ⁻¹'
      Set.range ((Spec.map (CommRingCat.ofHom
          (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom) ≫
        (lieAlgebraSchemeIso k H).inv).base)) := by
  let S : Set (PrimeSpectrum P) := Set.range (PrimeSpectrum.comap
    (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom)
  have hdense : Dense ((Subtype.val : closure S → PrimeSpectrum P) ⁻¹' S) := by
    simp [Subtype.dense_iff, Set.inter_eq_right.mpr subset_closure]
  rw [preimage_nilpotentConeι_range_orbitCoordinates he₀ hreg]
  exact hdense.preimage (nilpotentConeHomeomorphClosureOrbit he₀ hreg).isOpenMap

attribute [local instance] Comodule.prodTrivial in
/-- **Orbit-closure dimension of the nilpotent cone.** The Krull dimension of the nilpotent cone
equals the Krull dimension of the regular nilpotent adjoint orbit `G · e₀`. -/
theorem topologicalKrullDim_nilpotentCone_eq_topologicalKrullDim_range_projectiveOrbitMap_mk_one
    {e₀ : 𝔤} (he₀ : IsNilpotent (LieAlgebra.ad k 𝔤 e₀))
    (hreg : LieAlgebra.IsCentralizerRegular k e₀) :
    topologicalKrullDim (nilpotentCone k H) =
      topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap (H := H)
        ((e₀, 1) : 𝔤 × k) (Module.isUnimodular_mk_one e₀))) := by
  let I := nilpotentConeIdeal k H
  let φ : P →+* H := (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom
  have hrad : (nilpotentConeIdeal k H).radical = RingHom.ker φ :=
    (radical_nilpotentConeIdeal_eq_ker_orbitCoordinates he₀ hreg).trans
      (Ideal.ext fun _ ↦ Iff.rfl)
  have hzero_dim :
      topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set P)) =
        topologicalKrullDim (closure (Set.range (PrimeSpectrum.comap φ))) := by
    rw [PrimeSpectrum.closure_range_comap, ← hrad, PrimeSpectrum.zeroLocus_radical]
  calc
    topologicalKrullDim (nilpotentCone k H) = ringKrullDim (P ⧸ I) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec (.of (P ⧸ I))
    _ = topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set P)) :=
      (Ideal.topologicalKrullDim_zeroLocus I).symm
    _ = topologicalKrullDim (closure (Set.range (PrimeSpectrum.comap φ))) := hzero_dim
    _ = topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap (H := H)
          ((e₀, 1) : 𝔤 × k) (Module.isUnimodular_mk_one e₀))) :=
      Comodule.topologicalKrullDim_closure_range_comap_orbitCoordinates e₀

/-- **Dimension of the nilpotent cone (coordinate ring).** For a connected affine group of finite
type over an algebraically closed field of characteristic zero with Killing Lie algebra `𝔤`, the
coordinate ring of the nilpotent cone has Krull dimension `dim 𝔤 - rank 𝔤`. -/
theorem ringKrullDim_quotient_nilpotentConeIdeal :
    ringKrullDim (P ⧸ nilpotentConeIdeal k H) =
      ((Module.finrank k 𝔤 - LieAlgebra.rank k 𝔤 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨e₀, he₀, hreg⟩ := exists_isNilpotent_ad_isCentralizerRegular k 𝔤
  have hdim :=
    topologicalKrullDim_nilpotentCone_eq_topologicalKrullDim_range_projectiveOrbitMap_mk_one
      (k := k) (H := H) he₀ hreg
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec (.of _)] at hdim
  rw [hdim, topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad e₀]
  have hrk := LieAlgebra.isCentralizerRegular_iff_finrank_range_ad_add_rank_eq.mp hreg
  have hsub : Module.finrank k (LinearMap.range (LieAlgebra.ad k 𝔤 e₀)) =
      Module.finrank k 𝔤 - LieAlgebra.rank k 𝔤 := by omega
  rw [hsub]

/-- **Dimension of the nilpotent cone (scheme).** For a connected affine group of finite type over
an algebraically closed field of characteristic zero with Killing Lie algebra `𝔤`, the nilpotent
cone has topological Krull dimension `dim 𝔤 - rank 𝔤`. -/
theorem topologicalKrullDim_nilpotentCone :
    topologicalKrullDim (nilpotentCone k H) =
      ((Module.finrank k 𝔤 - LieAlgebra.rank k 𝔤 : ℕ) : WithBot ℕ∞) := by
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec (.of _),
    ringKrullDim_quotient_nilpotentConeIdeal]

end Connected

end NilpotentConeDimension

end TauCeti
