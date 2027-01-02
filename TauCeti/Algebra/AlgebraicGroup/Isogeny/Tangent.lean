/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Etale
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
import Mathlib.RingTheory.RingHom.Etale
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.Algebra.AlgebraicGroup.Isogeny.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.FormallySmooth
import TauCeti.Algebra.AlgebraicGroup.Tangent.Regularity

/-!
# Differentials of affine isogenies

The differential of an isogeny with étale scheme-theoretic kernel is bijective, over any
commutative base ring, with values in any coefficient algebra, and with no smoothness or
finiteness hypothesis on either group: the coordinate map is then étale. The differential
therefore gives a Lie algebra equivalence `lieEquivOfEtaleKernel` over any coefficient algebra,
and `cotangentDualLieEquivOfEtaleKernel` on the cotangent-dual Lie algebras. The kernel need not be
trivial: this comparison applies, for example, to central isogenies with nontrivial étale kernel.

Over a field the converse holds too: the differential of an isogeny is bijective exactly when its
kernel is étale, which distinguishes separable from inseparable isogenies in positive
characteristic. The converse uses the identification of the Lie algebra of the kernel with the
kernel of the differential. In characteristic zero the kernel of every isogeny is étale, by
Cartier's theorem (`IsIsogeny.algebraEtale_quotient_kernelHopfIdeal_of_charZero`), so
`cotangentDualLieEquivOfCharZero` supplies the equivalence without any kernel hypothesis.

Conversely, over a field a homomorphism from an affine group of finite type is an isogeny as soon as
its coordinate map and its differential are injective
(`TauCeti.CommHopfAlgCat.isIsogeny_of_injective_of_derivationCompLieHom_injective`).

An isogeny from a smooth affine group over a field preserves Lie dimension, with no hypothesis on
the target. Smoothness identifies Lie dimension with the Krull dimension of the coordinate ring,
which an isogeny preserves, and smoothness of the source descends to the target, whose coordinate
ring embeds in that of the source. No connectedness, centrality, or restriction on the
characteristic is needed. Over a commutative ring, it follows that an isogeny from a group with
smooth fibres preserves the dimensions of the fibres of the cotangent space at the identity
(`IsIsogeny.finrank_tensorProduct_cotangentSpace_eq`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §§2 and 10.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§6 and 11.

The étale-kernel results build on `CommHopfAlgCat.etale_iff_algebraEtale_quotient_kernelHopfIdeal`
and `BialgHom.derivationCompLieHom_bijective_of_formallyEtale`, and the converse over a field on
`CommHopfAlgCat.finrank_kernelLie`; the Lie dimension comparison uses
`HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim` and `IsIsogeny.ringKrullDim_eq`, and
descends smoothness with `IsIsogeny.finiteType_source` and
`AlgHom.smoothCommHopfAlgProperty_of_injective`.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat.IsIsogeny

universe u v

section CommRing

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R} {f : H ⟶ K}
  {B : Type*} [CommRing B] [Algebra R B]

/-- The differential of an isogeny with étale kernel is bijective on derivations with values in
any coefficient algebra. Neither group needs to be smooth or of finite type, and the base can be
any commutative ring. -/
theorem derivationCompLieHom_bijective_of_etaleKernel
    (hf : IsIsogeny f) (hker : Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal)) :
    Function.Bijective (derivationCompLieHom (B := B) f.hom) := by
  let _ := f.hom.toAlgHom.toRingHom.toAlgebra
  have : Algebra.Etale H K :=
    (CommHopfAlgCat.etale_iff_algebraEtale_quotient_kernelHopfIdeal f hf.faithfullyFlat).mpr hker
  exact f.hom.derivationCompLieHom_bijective_of_formallyEtale
    (inferInstance : Algebra.FormallyEtale H K)

/-- The differential of an isogeny with étale kernel, as a Lie algebra equivalence from the
source group to the target group, on derivations with values in any coefficient algebra. Neither
group needs to be smooth or of finite type. -/
noncomputable def lieEquivOfEtaleKernel (hf : IsIsogeny f)
    (hker : Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal)) :
    Derivation R K (Bialgebra.CounitAlgebra R K B) ≃ₗ⁅B⁆
      Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  LieEquiv.ofBijective (derivationCompLieHom (B := B) f.hom)
    (hf.derivationCompLieHom_bijective_of_etaleKernel hker)

/-- The forward Lie homomorphism of the equivalence is the differential. -/
@[simp]
theorem lieEquivOfEtaleKernel_toLieHom (hf : IsIsogeny f)
    (hker : Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal)) :
    (hf.lieEquivOfEtaleKernel (B := B) hker).toLieHom = derivationCompLieHom (B := B) f.hom := by
  ext d a
  rfl

/-- The Lie equivalence acts by precomposition of counit-valued derivations with the
coordinate map. Use `rw` with this lemma: registering it for `simp` would prevent cancellation
of the equivalence with its inverse. -/
theorem lieEquivOfEtaleKernel_apply (hf : IsIsogeny f)
    (hker : Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal))
    (d : Derivation R K (Bialgebra.CounitAlgebra R K B)) :
    hf.lieEquivOfEtaleKernel hker d = derivationComp (B := B) f.hom d := by
  calc
    hf.lieEquivOfEtaleKernel hker d = derivationCompLieHom (B := B) f.hom d :=
      congrArg (fun g ↦ g d) (hf.lieEquivOfEtaleKernel_toLieHom hker)
    _ = derivationComp (B := B) f.hom d := derivationCompLieHom_apply _ _

/-- The Lie equivalence acts pointwise by precomposition, transporting the resulting value
between the two counit coefficient algebras through the coefficient algebra `B`. -/
@[simp]
theorem lieEquivOfEtaleKernel_apply_apply (hf : IsIsogeny f)
    (hker : Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal))
    (d : Derivation R K (Bialgebra.CounitAlgebra R K B)) (a : H) :
    hf.lieEquivOfEtaleKernel hker d a =
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm
        (Bialgebra.CounitAlgebra.algEquivSelf R K B (d ((f.hom : H →ₐ[R] K) a))) := by
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  rw [AlgEquiv.apply_symm_apply]
  rw [lieEquivOfEtaleKernel_apply]
  exact algEquivSelf_derivationComp_apply f.hom d a

/-- The differential of an isogeny with étale kernel on the native cotangent-dual Lie algebras.
Neither group needs to be smooth or of finite type. -/
noncomputable def cotangentDualLieEquivOfEtaleKernel (hf : IsIsogeny f)
    (hker : Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal)) :
    Module.Dual R (Bialgebra.CotangentSpace R K) ≃ₗ⁅R⁆
      Module.Dual R (Bialgebra.CotangentSpace R H) :=
  (Derivation.cotangentDualLieEquiv (R := R) (H := K)).trans
    ((hf.lieEquivOfEtaleKernel (B := R) hker).trans
      (Derivation.cotangentDualLieEquiv (R := R) (H := H)).symm)

/-- The cotangent-dual Lie equivalence acts by the existing differential. Use `rw`:
a simp rule here would prevent cancellation with the inverse equivalence. -/
theorem cotangentDualLieEquivOfEtaleKernel_apply (hf : IsIsogeny f)
    (hker : Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal))
    (x : Module.Dual R (Bialgebra.CotangentSpace R K)) :
    hf.cotangentDualLieEquivOfEtaleKernel hker x = Derivation.dualCotangentMap f.hom x := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  simp only [cotangentDualLieEquivOfEtaleKernel, LieEquiv.trans_apply,
    Derivation.cotangentDualLieEquiv_apply,
    Derivation.cotangentDualLieEquiv_symm_apply, LinearEquiv.apply_symm_apply,
    lieEquivOfEtaleKernel_apply, Derivation.cotangentLinearEquiv_dualCotangentMap]

/-- The forward linear map of the cotangent-dual Lie equivalence is the differential. -/
@[simp]
theorem cotangentDualLieEquivOfEtaleKernel_toLinearMap (hf : IsIsogeny f)
    (hker : Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal)) :
    (hf.cotangentDualLieEquivOfEtaleKernel hker).toLinearMap =
      Derivation.dualCotangentMap f.hom := by
  apply LinearMap.ext
  intro x
  exact hf.cotangentDualLieEquivOfEtaleKernel_apply hker x

/-- The differential of an isogeny with étale kernel is bijective on cotangent duals. Neither
group needs to be smooth or of finite type. -/
theorem dualCotangentMap_bijective_of_etaleKernel (hf : IsIsogeny f)
    (hker : Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal)) :
    Function.Bijective (Derivation.dualCotangentMap f.hom) := by
  rw [← hf.cotangentDualLieEquivOfEtaleKernel_toLinearMap hker]
  exact (hf.cotangentDualLieEquivOfEtaleKernel hker).bijective

end CommRing

section Field

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k} {f : H ⟶ K}

/-- The differential of an isogeny over a field is bijective exactly when its scheme-theoretic
kernel is étale. This distinguishes separable isogenies from inseparable ones in positive
characteristic. Neither group needs to be smooth or of finite type. -/
theorem algebraEtale_quotient_kernelHopfIdeal_iff_bijective_derivationCompLieHom
    (hf : IsIsogeny f) :
    Algebra.Etale k (K ⧸ (kernelHopfIdeal f).toIdeal) ↔
      Function.Bijective (derivationCompLieHom (B := k) f.hom) := by
  refine ⟨hf.derivationCompLieHom_bijective_of_etaleKernel, fun hbij ↦ ?_⟩
  let _ := moduleFinite_quotient_kernelHopfIdeal hf.finite
  rw [HopfAlgebra.algebraEtale_iff_finrank_lie_eq_zero, finrank_kernelLie,
    (LieHom.ker_eq_bot _).mpr hbij.1]
  exact Module.finrank_zero_of_subsingleton

/-- An isogeny from a smooth affine group over any field preserves Lie dimension: the Lie
algebras of the source `Spec K` and the target `Spec H` have the same dimension, with no
hypothesis on the target. The coordinate arrow reverses the group-scheme arrow. -/
theorem finrank_lie_eq [Algebra.Smooth k K] (hf : IsIsogeny f) :
    Module.finrank k (Derivation k K (Bialgebra.CounitAlgebra k K k)) =
      Module.finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  have := hf.finiteType_source
  have : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff H).mp
    (f.hom.toAlgHom.smoothCommHopfAlgProperty_of_injective hf.injective)
  have hK := HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹Algebra.Smooth k K›
  have hH := HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹Algebra.Smooth k H›
  exact_mod_cast hK.trans (hf.ringKrullDim_eq.trans hH.symm)

end Field

section Fiber

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R} {f : H ⟶ K}

/-- An isogeny from an affine group over a commutative ring with a smooth fibre over a field `κ`
preserves the dimension of the fibre over `κ` of the cotangent space at the identity. -/
theorem finrank_tensorProduct_cotangentSpace_eq (hf : IsIsogeny f) (κ : Type u) [Field κ]
    [Algebra R κ] [hs : Algebra.Smooth κ (κ ⊗[R] K)] :
    Module.finrank κ (κ ⊗[R] Bialgebra.CotangentSpace R H) =
      Module.finrank κ (κ ⊗[R] Bialgebra.CotangentSpace R K) := by
  have : Algebra.Smooth κ (CommHopfAlgCat.baseChange (K := κ) K) := hs
  have key (L : _root_.CommHopfAlgCat.{u} R) :
      Module.finrank κ (κ ⊗[R] Bialgebra.CotangentSpace R L) =
        Module.finrank κ (Derivation κ (CommHopfAlgCat.baseChange (K := κ) L)
          (Bialgebra.CounitAlgebra κ (CommHopfAlgCat.baseChange (K := κ) L) κ)) :=
    (Bialgebra.cotangentSpaceBaseChangeEquiv R κ L).finrank_eq.trans
      Derivation.finrank_eq_finrank_cotangentSpace.symm
  rw [key, key]
  exact hf.baseChange.finrank_lie_eq.symm

end Fiber

section CharZero

variable {k : Type u} [Field k] [CharZero k] {H K : _root_.CommHopfAlgCat.{v} k} {f : H ⟶ K}

/-- In characteristic zero the differential of an affine isogeny identifies the actual
cotangent-dual Lie algebras. Neither group needs to be of finite type, and no connectedness or
centrality hypothesis is needed. -/
noncomputable def cotangentDualLieEquivOfCharZero (hf : IsIsogeny f) :
    Module.Dual k (Bialgebra.CotangentSpace k K) ≃ₗ⁅k⁆
      Module.Dual k (Bialgebra.CotangentSpace k H) :=
  hf.cotangentDualLieEquivOfEtaleKernel hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero

/-- The characteristic-zero Lie equivalence acts by the differential on cotangent duals.
Use `rw` to retain cancellation of the equivalence and its inverse during simplification. -/
theorem cotangentDualLieEquivOfCharZero_apply (hf : IsIsogeny f)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    hf.cotangentDualLieEquivOfCharZero x = Derivation.dualCotangentMap f.hom x := by
  simp only [cotangentDualLieEquivOfCharZero, cotangentDualLieEquivOfEtaleKernel_apply]

/-- The forward linear map of the characteristic-zero Lie equivalence is the differential. -/
@[simp]
theorem cotangentDualLieEquivOfCharZero_toLinearMap (hf : IsIsogeny f) :
    hf.cotangentDualLieEquivOfCharZero.toLinearMap = Derivation.dualCotangentMap f.hom := by
  apply LinearMap.ext
  intro x
  exact hf.cotangentDualLieEquivOfCharZero_apply x

/-- The differential of a characteristic-zero affine isogeny is bijective on cotangent duals. -/
theorem dualCotangentMap_bijective_of_charZero (hf : IsIsogeny f) :
    Function.Bijective (Derivation.dualCotangentMap f.hom) := by
  rw [← hf.cotangentDualLieEquivOfCharZero_toLinearMap]
  exact hf.cotangentDualLieEquivOfCharZero.bijective

end CharZero

end TauCeti.CommHopfAlgCat.IsIsogeny

namespace TauCeti.CommHopfAlgCat

universe u

/-- **A criterion for isogenies.** Over a field, let `f` be the coordinate map of a homomorphism
`G → G'` of affine groups with `G` of finite type. If `f` is injective, so that `G → G'` is
faithfully flat, and the differential `Lie(G) → Lie(G')` is injective, then `G → G'` is an isogeny.
The finite type is needed: the coordinate ring of an infinite profinite group has zero Lie algebra,
but it is not finite over the base field. -/
theorem isIsogeny_of_injective_of_derivationCompLieHom_injective {k : Type u} [Field k]
    {H K : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k K] {f : H ⟶ K}
    (hf : Function.Injective f.hom)
    (hd : Function.Injective (derivationCompLieHom (B := k) f.hom)) : IsIsogeny f :=
  (isShortExact_mkQuotient_kernelHopfIdeal f
    (f.faithfullyFlat_of_injective hf)).isIsogeny_iff_moduleFinite.2
      (moduleFinite_quotient_kernelHopfIdeal_of_derivationCompLieHom_injective hd)

end TauCeti.CommHopfAlgCat
