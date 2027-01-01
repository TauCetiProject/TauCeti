/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.RingTheory.Smooth.Generic

/-!
# Short exact sequences with smooth kernel spread out

Let `A` be a domain with fraction field `K`, let `G → Q` be a homomorphism of affine group schemes
of finite type over `A`, and let `N` be its scheme-theoretic kernel. If `G → Q` is a quotient map
with smooth kernel on the generic fibres, then it is one over a nonempty principal open subset of
`Spec A`: there `1 → N → G → Q → 1` is a short exact sequence and `N` is smooth.

A quotient map with smooth kernel is a smooth surjection, and smooth surjections of affine schemes
of finite type over `A` spread out
(`AlgHom.exists_ne_zero_forall_smooth_and_faithfullyFlat_lTensor`).

## Main results

* `TauCeti.CommHopfAlgCat.exists_ne_zero_forall_isShortExact_baseChangeMap`: a sequence which is
  short exact with smooth kernel on the generic fibre is so after inverting a nonzero element of the
  base.

## References

* A. Grothendieck, J. Dieudonné, *EGA IV₃*, Théorème 8.10.5, and *EGA IV₄*, Proposition 17.7.8.
-/

public section

open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w x

/-- **Short exact sequences with smooth kernel spread out from the generic fibre.** Let `A` be a
domain with fraction field `K`, and let `G → Q` be a homomorphism with scheme-theoretic kernel `N`
of affine group schemes of finite type over `A`. If `G → Q` is faithfully flat with smooth kernel
over `K`, then there is a nonzero `a : A` such that `1 → N → G → Q → 1` is short exact and `N` is
smooth over every `A`-algebra `B` in which `a` is a unit. -/
theorem exists_ne_zero_forall_isShortExact_baseChangeMap {A : Type u} [CommRing A]
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K] {Q G N : _root_.CommHopfAlgCat.{w} A}
    [Algebra.FiniteType A Q] [Algebra.FiniteType A G] {p : Q ⟶ G} {i : G ⟶ N}
    (hi : Function.Surjective i.hom)
    (hker : RingHom.ker i.hom.toAlgHom.toRingHom = (kernelHopfIdeal p).toIdeal)
    (hp : (baseChangeMap (K := K) p).hom.toAlgHom.toRingHom.FaithfullyFlat)
    [Algebra.Smooth K (K ⊗[A] N)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (B : Type x) [CommRing B] [Algebra A B], IsUnit (algebraMap A B a) →
      IsShortExact (baseChangeMap (K := B) p) (baseChangeMap (K := B) i) ∧
        Algebra.Smooth B (B ⊗[A] N) := by
  have hs := (isShortExact_baseChangeMap_of_faithfullyFlat hi hker hp).smooth_iff_algebraSmooth.mpr
    inferInstance
  -- The algebra map underlying `baseChangeMap p` is `id ⊗ p`.
  rw [hom_baseChangeMap, Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom] at hs hp
  obtain ⟨a, ha, h⟩ :=
    AlgHom.exists_ne_zero_forall_smooth_and_faithfullyFlat_lTensor.{x} K p.hom.toAlgHom hs hp
  refine ⟨a, ha, fun B _ _ hB ↦ ?_⟩
  obtain ⟨hsB, hpB⟩ := h B hB
  have hB := isShortExact_baseChangeMap_of_faithfullyFlat hi hker hpB
  exact ⟨hB, hB.smooth_iff_algebraSmooth.mp hsB⟩

end TauCeti.CommHopfAlgCat
