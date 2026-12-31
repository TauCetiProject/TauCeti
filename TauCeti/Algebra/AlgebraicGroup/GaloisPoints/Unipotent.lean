/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Primitive
import TauCeti.Algebra.AlgebraicGroup.Unipotent.AdditiveSection
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CentralSeries
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected
import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Galois cohomology of unipotent groups in characteristic zero

Let `U` be a unipotent affine group of finite type over a field `k` of characteristic zero. Then
`H¹(Gal(L/k), U(L))` is trivial for every normal extension `L/k`, finite or infinite. The proof is
by dévissage along a central series of `U` whose successive quotients embed in `𝔾ₐ`. At each step
the coordinate in `𝔾ₐ` of a cocycle is a coboundary by the additive Hilbert 90, and it is split off
by a one-parameter subgroup of `U` that is defined over `k`.

Consequently a quotient homomorphism `G → Q` of affine groups of finite type over `k` with unipotent
kernel is surjective on rational points. For a Levi quotient of a parabolic subgroup `P`, whose
kernel is the unipotent radical, this says that `P(k) → M(k)` is surjective.

In characteristic `p` the first statement can fail for the constant group `ℤ/p`, whose cohomology
is `k/{a ^ p - a}` for `L` separably closed. The second fails for the Frobenius `𝔾ₐ → 𝔾ₐ` over an
imperfect field, whose kernel is the unipotent group `α_p`.

## Main results

* `TauCeti.unipotentCommHopfAlgProperty.subsingleton_nonabelianH1`: the first Galois cohomology of a
  unipotent group in characteristic zero is trivial.
* `CommHopfAlgCat.Hom.mapDomain_surjective_of_unipotent_kernel`: quotient homomorphisms with
  unipotent kernel are surjective on rational points in characteristic zero.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter III, §2.1, Proposition 6.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup TauCeti.CommHopfAlgCat WithConv

namespace TauCeti.unipotentCommHopfAlgProperty

universe u v w

variable {k : Type u} [Field k] {L : Type w} [Field L] [Algebra k L]

variable [CharZero k] [Normal k L]

open GaloisPoints in
/-- The inductive step: let `V(I)` be a unipotent closed subgroup, and `V(J)` a closed subgroup
containing the kernel of a homomorphism `x : V(I) → 𝔾ₐ`. A cocycle with values in `V(I)` is
cohomologous to one with values in `V(J)`. -/
private theorem exists_twist_mem_of_sup_span {H : _root_.CommHopfAlgCat.{v} k}
    [Algebra.FiniteType k H] {I J : HopfIdeal k H}
    (hI : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient H I)) {x : H}
    (hx : Bialgebra.IsPrimitiveElem k (Ideal.Quotient.mk I.toIdeal x))
    (hJ : J.toIdeal ≤ I.toIdeal ⊔ Ideal.span {x})
    (f : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L))
    (hf : ∀ σ, (equiv k H L).symm (f σ) ∈ quotientPointsSubgroup H I (CommAlgCat.of k L)) :
    ∃ b, ∀ σ, (equiv k H L).symm (f.twist b σ) ∈
      quotientPointsSubgroup H J (CommAlgCat.of k L) := by
  obtain ⟨φ, -, hφ⟩ := hI.exists_bialgHom_forall_inv_mul_mul_inv_mem hx hJ
  have hx' : Bialgebra.IsPrimitiveElem k ((CommHopfAlgCat.mkQuotient H I).hom x) := by
    rwa [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk]
  -- The coordinate `x` of the cocycle is a coboundary.
  have hσ (σ : L ≃ₐ[k] L) (g : GaloisPoints k H L)
      (hg : (equiv k H L).symm g ∈ quotientPointsSubgroup H I (CommAlgCat.of k L)) :
      (equiv k H L).symm (σ • g) ∈ quotientPointsSubgroup H I (CommAlgCat.of k L) := by
    rw [mem_quotientPointsSubgroup_iff] at hg ⊢
    exact fun a ha ↦ by rw [equiv_symm_smul_apply, hg a ha, map_zero]
  obtain ⟨t, ht⟩ := isCoboundary₁_of_isCocycle₁_of_isLocallyConstant
    (f := fun σ ↦ ((equiv k H L).symm (f σ)).ofConv x) (fun σ τ ↦ by
      dsimp only
      rw [f.apply_mul, map_mul, HopfIdeal.convMul_apply_of_isPrimitiveElem hx' (hf σ)
        (hσ σ _ (hf τ)), equiv_symm_smul_apply, add_comm, AlgEquiv.smul_def])
    (((IsLocallyConstant.iff_continuous _).2 f.continuous).comp
      fun g ↦ ((equiv k H L).symm g).ofConv x)
  -- The one-parameter subgroup `θ` given by `φ` commutes with the Galois action.
  let θ : Multiplicative L →* WithConv (H →ₐ[k] L) :=
    (BialgHom.mapDomain φ).comp (gaPointsMulEquiv (R := k)).symm.toMonoidHom
  have hθ (σ : L ≃ₐ[k] L) (a : L) :
      σ • equiv k H L (θ (.ofAdd a)) = equiv k H L (θ (.ofAdd (σ a))) := by
    apply (equiv k H L).symm.injective
    rw [equiv_symm_smul, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    exact BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm φ _ a
  -- Twisting by the point `θ(-t)` removes the coordinate `x`.
  refine ⟨equiv k H L (θ (.ofAdd (-t))), fun σ ↦ ?_⟩
  have htwist : (equiv k H L).symm (f.twist (equiv k H L (θ (.ofAdd (-t)))) σ) =
      (θ (.ofAdd (-t)))⁻¹ * (equiv k H L).symm (f σ) * (θ (.ofAdd (σ t)))⁻¹ := by
    rw [NonabelianH1.Cocycle.twist_apply, hθ, map_neg σ]
    simp only [map_mul, map_inv, MulEquiv.symm_apply_apply, ofAdd_neg]
  rw [htwist]
  exact hφ L _ (hf σ) (-t) (σ t) ((neg_add_eq_sub t (σ t)).trans (ht σ))

/-- **The first Galois cohomology of a unipotent group is trivial** in characteristic zero: for a
unipotent affine group `U` of finite type over `k` and a normal extension `L/k`, finite or infinite,
`H¹(Gal(L/k), U(L))` is trivial. -/
theorem subsingleton_nonabelianH1 {H : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k H]
    (hH : unipotentCommHopfAlgProperty k H) (L : Type w) [Field L] [Algebra k L] [Normal k L] :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L)) := by
  obtain ⟨N, I, hI, -, hN, hstep⟩ := hH.exists_isDescendingCentralSeries
  refine subsingleton_of_forall_eq 1 fun c ↦ c.induction_on fun f ↦ ?_
  -- Move the cocycle down the central series.
  have key (m : ℕ) : ∃ b, ∀ σ, (GaloisPoints.equiv k H L).symm (f.twist b σ) ∈
      quotientPointsSubgroup H (I m) (CommAlgCat.of k L) := by
    induction m with
    | zero =>
      exact ⟨1, fun σ ↦ by rw [hI.zero_eq_bot, CommHopfAlgCat.quotientPointsSubgroup_bot]; trivial⟩
    | succ m ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨x, hx, hxI⟩ := hstep m
      obtain ⟨b', hb'⟩ := exists_twist_mem_of_sup_span
        (hH.of_surjective (CommHopfAlgCat.mkQuotient H (I m)).hom
          (CommHopfAlgCat.mkQuotient_surjective H (I m))) hx hxI.le (f.twist b) hb
      exact ⟨b * b', by rwa [← NonabelianH1.Cocycle.twist_twist]⟩
  obtain ⟨b, hb⟩ := key N
  rw [hN] at hb
  refine NonabelianH1.mk_eq_mk_iff.2 ⟨b, fun σ ↦ (GaloisPoints.equiv k H L).symm.injective ?_⟩
  rw [NonabelianH1.Cocycle.one_apply, map_one, ← NonabelianH1.Cocycle.twist_apply]
  exact (eq_one_of_mem_quotientPointsSubgroup_augmentation H _ (hb σ)).symm

end TauCeti.unipotentCommHopfAlgProperty

namespace CommHopfAlgCat.Hom

universe u

variable {k : Type u} [Field k] [CharZero k]

open TauCeti GaloisPoints in
/-- **Quotients by unipotent groups are surjective on rational points** in characteristic zero. Let
`f` be the coordinate map of a homomorphism `G → Q` of affine groups, where `G` is of finite type.
If `f` is injective, so that `G → Q` is a quotient homomorphism, and the kernel of `G → Q` is
unipotent, then `G(k) → Q(k)` is surjective. -/
theorem mapDomain_surjective_of_unipotent_kernel {H K : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k K] (f : H ⟶ K) (hf : Function.Injective f.hom)
    (hker : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient K (kernelHopfIdeal f))) :
    Function.Surjective (BialgHom.mapDomain (A := k) f.hom) := by
  -- The sequence `1 → N(L) → G(L) → Q(L) → 1` is exact over an algebraic closure `L`.
  let L := AlgebraicClosure k
  have hff := f.faithfullyFlat_of_injective hf
  have hE := K.isGroupExtension_quotientGaloisPointsHom_of_comap_surjective
    (I := kernelHopfIdeal f) L f (.of_comp_finiteType (f := Algebra.ofId k H)
      (by
        rw [Subsingleton.elim (f.hom.toAlgHom.comp _) (Algebra.ofId k K)]
        exact RingHom.finiteType_algebraMap.mpr ‹_›))
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2 fun g ↦
      (galoisPointsMap_eq_one_iff L f g).trans (K.mem_range_quotientGaloisPointsHom_iff _ L g).symm
  have : Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (Multiplicative (Additive
      (GaloisPoints k (CommHopfAlgCat.quotient K (kernelHopfIdeal f)) L)))) := by
    have := hker.subsingleton_nonabelianH1 L
    exact (NonabelianH1.mapEquiv (ContinuousMulEquiv.multiplicativeAdditive
      (GaloisPoints k (CommHopfAlgCat.quotient K (kernelHopfIdeal f)) L))
      fun σ x ↦ by simp).injective.subsingleton
  intro y
  obtain ⟨x, hx, hxy⟩ := (hE.connecting_eq_one_iff
    (c := ⟨ofRational k H L y, fun σ ↦ smul_ofRational σ y⟩)).mp (Subsingleton.elim _ _)
  obtain ⟨x, rfl⟩ := mem_range_ofRational_iff.mpr hx
  exact ⟨x, ofRational_injective k H L ((map_ofRational f.hom x).symm.trans hxy)⟩

end CommHopfAlgCat.Hom
