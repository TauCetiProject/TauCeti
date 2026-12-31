/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.FiniteType.EqualizerIdeal
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Trivial and equal closed subgroups, fibre by fibre

Let `N = Spec (H / J)` be a closed subgroup, of finite type over the base ring `R`, of an affine
group scheme `Spec H`. If every fibre of `N` over a point of `Spec R` is trivial, then `N` is
trivial. No flatness of `N` or of `H` is assumed.

The augmentation ideal `I` of `H / J` is finitely generated, because `N` is of finite type. It is
the kernel of the counit, a split surjection onto `R`, so its formation commutes with base change.
The fibre of `I` at a point of `N` lying over `p` is therefore a quotient of a base change of the
augmentation ideal of the fibre `N_p`, so it vanishes, and `I = 0` by Nakayama's lemma.

Triviality of a fibre passes to larger residue fields, so over a local domain of dimension at most
one, for example a discrete valuation ring, it is enough to look at the generic fibre and at the
special fibre. If `N` is finite over a local ring, then `I` is a finite module over the base, and
the special fibre is enough.

More generally, let `N' ⊆ N` be closed subgroups, with `N` of finite type and `N'` flat and of
finite presentation over `R`. If `N'` and `N` have the same fibres, then `N' = N`: the kernel of the
restriction of functions from `N` to `N'` is finitely generated, and by flatness of `N'` its
formation commutes with base change, so the same argument shows that it vanishes.

## Main results

* `TauCeti.HopfIdeal.eq_of_le_of_forall_residueField`: a flat finitely presented closed subgroup of
  a closed subgroup of finite type is equal to it if all fibres are equal.
* `TauCeti.HopfIdeal.eq_augmentation_of_forall_residueField`: a closed subgroup of finite type with
  trivial fibres is trivial.
* `TauCeti.HopfIdeal.eq_augmentation_of_dimensionLEOne`: over a local domain of dimension at most
  one it is enough that the generic fibre and the special fibre are trivial.
* `TauCeti.HopfIdeal.eq_augmentation_of_finite`: over a local ring a finite closed subgroup is
  trivial if its special fibre is.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* IV₄, Proposition 17.2.6
  (monomorphisms locally of finite type, fibre by fibre).
-/

public section

open TensorProduct TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u v

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

/-- If the closed subgroup `Spec (H / J)` becomes trivial over an `R`-algebra `K`, then the
augmentation ideal of `H / J` vanishes after base change to `K`. -/
theorem subsingleton_tensorProduct_ker_counit (J : HopfIdeal R H) {K : Type*} [CommRing K]
    [Algebra R K] (h : baseChangeHopfIdeal (K := K) J =
      augmentation K (baseChange (K := K) H)) :
    Subsingleton (K ⊗[R] LinearMap.ker (Coalgebra.counit (R := R) (A := H ⧸ J.toIdeal))) := by
  -- The base change of `H / J` is trivial, so its counit is injective.
  refine LinearMap.subsingleton_tensorProduct_ker Bialgebra.counit_surjective
    ((injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_)
  obtain ⟨w, rfl⟩ := baseChangeMap_surjective (K := K) (H.mkQuotient J)
    (H.mkQuotient_surjective J) z
  rw [← mem_baseChangeHopfIdeal_iff, h, mem_augmentation,
    ← CoalgHomClass.counit_comp_apply (baseChangeMap (K := K) (H.mkQuotient J)).hom]
  -- The coalgebra underlying `baseChange (H.quotient J)` is by definition `K ⊗ (H / J)`.
  refine (TauCeti.Coalgebra.baseChange_counit_eq_rid K _).trans ?_
  rw [← LinearMap.baseChange_eq_lTensor, hz, map_zero]

/-- **A closed subgroup of finite type with trivial fibres is trivial.** Here `Spec (H / J)` is a
closed subgroup of finite type, not necessarily flat, of an affine group scheme over any commutative
ring. -/
theorem eq_augmentation_of_forall_residueField (J : HopfIdeal R H)
    [Algebra.FiniteType R (H ⧸ J.toIdeal)]
    (h : ∀ p : PrimeSpectrum R, baseChangeHopfIdeal (K := p.asIdeal.ResidueField) J =
      augmentation p.asIdeal.ResidueField (baseChange (K := p.asIdeal.ResidueField) H)) :
    J = augmentation R H := by
  let N := H ⧸ J.toIdeal
  let I : Ideal N := RingHom.ker (Bialgebra.counitAlgHom R N : N →+* R)
  have : Module.Finite N I :=
    Module.Finite.iff_fg.mpr (AlgHom.fg_ker_of_finiteType (Bialgebra.counitAlgHom R N))
  rw [← augmentation_quotient_eq_bot_iff, ← toIdeal_eq_bot_iff, augmentation_toIdeal,
    ← Submodule.subsingleton_iff_eq_bot]
  have hI : I.restrictScalars R = LinearMap.ker (Coalgebra.counit (R := R) (A := N)) := by
    ext x
    simp [I]
  refine Module.subsingleton_of_forall_residueField_tensorProduct (R := R) (A := N) fun p ↦ ?_
  have := J.subsingleton_tensorProduct_ker_counit (h p)
  rw [← hI] at this
  exact (((I.restrictScalarsEquiv R N).restrictScalars R).lTensor
    p.asIdeal.ResidueField).symm.toEquiv.subsingleton

/-- **Closed subgroups with equal fibres are equal.** Let `Spec (H / J)` be a closed subgroup of
`Spec (H / I)`, where `H / I` is of finite type and `H / J` is flat and of finite presentation over
`R`. If the two subgroups have the same fibre at every prime of `R`, then they are equal. -/
theorem eq_of_le_of_forall_residueField {I J : HopfIdeal R H} [Algebra.FiniteType R (H ⧸ I.toIdeal)]
    [Algebra.FinitePresentation R (H ⧸ J.toIdeal)] [Module.Flat R (H ⧸ J.toIdeal)] (hle : I ≤ J)
    (h : ∀ p : PrimeSpectrum R, baseChangeHopfIdeal (K := p.asIdeal.ResidueField) I =
      baseChangeHopfIdeal (K := p.asIdeal.ResidueField) J) : I = J := by
  let f : H ⧸ I.toIdeal →ₐ[R] H ⧸ J.toIdeal :=
    Ideal.Quotient.factorₐ R (toIdeal_le_toIdeal.mpr hle)
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective (toIdeal_le_toIdeal.mpr hle)
  let K : Ideal (H ⧸ I.toIdeal) := RingHom.ker (f : H ⧸ I.toIdeal →+* H ⧸ J.toIdeal)
  have : Module.Finite (H ⧸ I.toIdeal) K := by
    let := f.toAlgebra
    have : IsScalarTower R (H ⧸ I.toIdeal) (H ⧸ J.toIdeal) :=
      .of_algebraMap_eq' f.comp_algebraMap.symm
    have := Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R (H ⧸ I.toIdeal)
      (H ⧸ J.toIdeal)
    exact Module.Finite.iff_fg.mpr (Algebra.FinitePresentation.ker_fG_of_surjective
      (Algebra.ofId (H ⧸ I.toIdeal) (H ⧸ J.toIdeal)) hf)
  have hK : Subsingleton K := by
    refine Module.subsingleton_of_forall_residueField_tensorProduct (R := R)
      (A := H ⧸ I.toIdeal) fun p ↦ ?_
    -- The fibre of `f` is injective, since its source and its target are the same quotient.
    refine LinearMap.subsingleton_tensorProduct_ker (f := f.toLinearMap) hf
      ((injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_)
    obtain ⟨w, rfl⟩ := baseChangeMap_surjective (K := p.asIdeal.ResidueField) (H.mkQuotient I)
      (H.mkQuotient_surjective I) z
    rw [← mem_baseChangeHopfIdeal_iff, h, mem_baseChangeHopfIdeal_iff]
    refine Eq.trans ?_ hz
    clear hz
    -- The coordinate ring of `baseChange H` is by definition `κ(p) ⊗ H`.
    induction (w : p.asIdeal.ResidueField ⊗[R] H) using TensorProduct.inductionOn with
    | tmul c x => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  refine le_antisymm hle fun x hx ↦ ?_
  have : (⟨Ideal.Quotient.mk _ x, Ideal.Quotient.eq_zero_iff_mem.mpr hx⟩ : K) = 0 :=
    Subsingleton.elim _ _
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val this)

/-- **A finite closed subgroup over a local ring is trivial if its special fibre is.** The subgroup
need not be flat. -/
theorem eq_augmentation_of_finite [IsLocalRing R] (J : HopfIdeal R H)
    [Module.Finite R (H ⧸ J.toIdeal)]
    (h : baseChangeHopfIdeal (K := IsLocalRing.ResidueField R) J =
      augmentation (IsLocalRing.ResidueField R) (baseChange (K := IsLocalRing.ResidueField R) H)) :
    J = augmentation R H := by
  have : Module.Finite R (LinearMap.ker (Coalgebra.counit (R := R) (A := H ⧸ J.toIdeal))) :=
    Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker _ Bialgebra.counit_surjective)
  have hbot := Submodule.subsingleton_iff_eq_bot.mp
    (IsLocalRing.subsingleton_tensorProduct.mp (J.subsingleton_tensorProduct_ker_counit h))
  rw [← augmentation_quotient_eq_bot_iff]
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [mem_augmentation, ← LinearMap.mem_ker, hbot, Submodule.mem_bot] at hx
  exact hx ▸ zero_mem _

/-- **A closed subgroup over a local domain of dimension at most one is trivial if its generic and
special fibres are.** The base may for example be a discrete valuation ring. The subgroup is of
finite type but need not be flat. -/
theorem eq_augmentation_of_dimensionLEOne [IsLocalRing R] [Ring.DimensionLEOne R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (J : HopfIdeal R H)
    [Algebra.FiniteType R (H ⧸ J.toIdeal)]
    (hK : baseChangeHopfIdeal (K := K) J = augmentation K (baseChange (K := K) H))
    (hκ : baseChangeHopfIdeal (K := IsLocalRing.ResidueField R) J =
      augmentation (IsLocalRing.ResidueField R) (baseChange (K := IsLocalRing.ResidueField R) H)) :
    J = augmentation R H := by
  refine J.eq_augmentation_of_forall_residueField fun p ↦ ?_
  by_cases hp : p.asIdeal = ⊥
  · have hinj : Function.Injective (Algebra.ofId R p.asIdeal.ResidueField) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have := Ideal.algebraMap_residueField_eq_zero.mp hx
      rwa [hp, Ideal.mem_bot] at this
    exact J.baseChangeHopfIdeal_eq_augmentation_of_algHom (IsFractionRing.liftAlgHom hinj) hK
  · have hm : p.asIdeal = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal hp)
    -- `IsLocalRing.ResidueField R` is by definition the quotient of `R` by its maximal ideal.
    exact J.baseChangeHopfIdeal_eq_augmentation_of_algHom
      (Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal R) (Algebra.ofId R p.asIdeal.ResidueField)
        fun x hx ↦ Ideal.algebraMap_residueField_eq_zero.mpr (hm ▸ hx)) hκ

end TauCeti.HopfIdeal
