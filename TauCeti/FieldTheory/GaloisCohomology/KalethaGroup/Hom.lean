/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient.Reciprocity
import TauCeti.Algebra.GroupAction.Trivial

/-!
# Homomorphisms out of Kaletha's group `u`

Let `F` be a field with absolute Galois group `Γ`, let `u = lim u_{E/F,n}` be Kaletha's profinite
group (`TauCeti.KalethaGroup`) and let `Z` be a `Γ`-module. This file proves Kaletha's formula (3.3)

```text
Hom(u_{E/F,n}, Z)^Γ ≃ ker (N_{E/F} : Hom(μ_n, Z)^{Γ_E} → Hom(μ_n, Z)^Γ)
```

and that for discrete `Z` every continuous equivariant homomorphism `u → Z` comes from a finite
level. When `Z` is split over `E` and `E` contains the `n`-th roots of unity `Γ_E` acts trivially on
`Hom(μ_n, Z)`, and the right hand side is the kernel of the norm of `Gal(E/F)` on `Hom(μ_n, Z)`, as
it is written by Kaletha.

As an example, there are exactly two continuous equivariant homomorphisms `u → μ₂` as soon as `F` is
of characteristic different from two and has a finite Galois extension of even degree, for instance
for a `p`-adic field and for the real numbers.

## Main definitions

* `TauCeti.KalethaGroup.levelHomEquiv`: Kaletha's formula (3.3).

## Main results

* `TauCeti.KalethaGroup.levelHomEquiv_precomp_transition`: naturality of (3.3) in the level.
* `TauCeti.KalethaGroup.exists_comp_proj_eq`: a continuous equivariant homomorphism from `u` to a
  discrete module factors through a finite level.
* `TauCeti.KalethaGroup.natCard_hom_level_kummerCoeff_two`: there are two equivariant homomorphisms
  `u_{E/F,n} → μ₂` when `n` and `[E : F]` are even.
* `TauCeti.KalethaGroup.natCard_hom_kummerCoeff_two`: there are two continuous equivariant
  homomorphisms `u → μ₂` when `2 ≠ 0` in `F` and `F` has a finite Galois extension of even degree.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.1, (3.3).
-/

public section

noncomputable section

namespace TauCeti.KalethaGroup

open ContCohomology

variable {F : Type*} [Field F]

section LevelHom

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable (N : Type*) [AddCommGroup N] [DistribMulAction (AbsoluteGaloisGroup F) N]

/-- **Kaletha's formula (3.3)**: the equivariant homomorphisms `u_{E/F,n} → Z` are the
`Γ_E`-equivariant homomorphisms `μ_n → Z` killed by the norm of `E / F`. -/
def levelHomEquiv (i : Index F) :
    H0 (AbsoluteGaloisGroup F) (InternalHom (AbsoluteGaloisGroup F) (Level i) N) ≃+
      (explicitCor0 (AbsoluteGaloisGroup F)
        (InternalHom (AbsoluteGaloisGroup F) (KummerCoeff F i.exponent) N) i.subgroup).ker :=
  CoindQuotient.invariantHomEquiv _ N i.isOpen_subgroup

variable {N}

/-- The homomorphism `μ_n → Z` attached to `ψ : u_{E/F,n} → Z` takes `ζ` to the value of `ψ` at the
class of the coinduced function supported on `Γ_E` with value `ζ` at `1`. -/
@[simp]
theorem levelHomEquiv_apply (i : Index F)
    (ψ : H0 (AbsoluteGaloisGroup F) (InternalHom (AbsoluteGaloisGroup F) (Level i) N))
    (ζ : KummerCoeff F i.exponent) :
    (levelHomEquiv N i ψ).val.val.toAddMonoidHom ζ =
      ψ.val.toAddMonoidHom (Level.single i 1 ζ) := by
  rw [← Level.mk_single, Level.mk_apply]
  exact CoindQuotient.invariantHomEquiv_apply _ ψ ζ

/-- The homomorphism `u_{E/F,n} → Z` attached to a `Γ_E`-equivariant `φ : μ_n → Z` of norm zero
takes the class of `f` to `∑ x, x • φ (f x⁻¹)`, over `x : Γ ⧸ Γ_E`. -/
@[simp]
theorem levelHomEquiv_symm_apply_mk (i : Index F)
    (φ : (explicitCor0 (AbsoluteGaloisGroup F)
      (InternalHom (AbsoluteGaloisGroup F) (KummerCoeff F i.exponent) N) i.subgroup).ker)
    (f : DiscreteCoind (AbsoluteGaloisGroup F) i.subgroup (KummerCoeff F i.exponent)) :
    ((levelHomEquiv N i).symm φ).val.toAddMonoidHom (Level.mk i f) =
      ∑ x : AbsoluteGaloisGroup F ⧸ i.subgroup,
        x.out • φ.val.val.toAddMonoidHom (f x.out⁻¹) := by
  rw [Level.mk_apply]
  exact CoindQuotient.invariantHomEquiv_symm_apply_mk _ φ f

/-- **Naturality of (3.3) in the level**: composition with the transition map
`u_{E'/F,n'} → u_{E/F,n}` corresponds to composition with the power map `μ_{n'} → μ_n`. -/
theorem levelHomEquiv_precomp_transition {i j : Index F} (h : i ≤ j)
    (ψ : H0 (AbsoluteGaloisGroup F) (InternalHom (AbsoluteGaloisGroup F) (Level i) N)) :
    (levelHomEquiv N j (explicitCoeff0 _ _
        (InternalHom.precomp _ (transition h)) ψ)).val.val.toAddMonoidHom =
      (levelHomEquiv N i ψ).val.val.toAddMonoidHom.comp
        (kummerCoeffPow F h.2 : KummerCoeff F j.exponent →+ KummerCoeff F i.exponent) :=
  AddMonoidHom.ext fun ζ => by
    rw [levelHomEquiv_apply, coe_explicitCoeff0, InternalHom.toAddMonoidHom_precomp,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, levelHomEquiv_apply]
    exact congrArg ψ.val.toAddMonoidHom (transition_single h 1 ζ)

end LevelHom

/-- **A continuous equivariant homomorphism from `u` to a discrete module factors through a finite
level.** -/
theorem exists_comp_proj_eq {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (AbsoluteGaloisGroup F) A] (f : KalethaGroup F →+[AbsoluteGaloisGroup F] A)
    (hf : Continuous f) :
    ∃ (i : Index F) (g : Level i →+[AbsoluteGaloisGroup F] A), g.comp (proj i) = f := by
  obtain ⟨i, -, hi⟩ := hasBasis_nhds_zero.mem_iff.1 <| hf.continuousAt.preimage_mem_nhds
    ((isOpen_discrete {(0 : A)}).mem_nhds (map_zero f))
  let g : Level i →+ A := (proj i : KalethaGroup F →+ Level i).liftOfSurjective (proj_surjective i)
    ⟨(f : KalethaGroup F →+ A), fun _ hx => hi hx⟩
  have hg (x : KalethaGroup F) : g (proj i x) = f x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have hsmul (σ : AbsoluteGaloisGroup F) (y : Level i) : g (σ • y) = σ • g y := by
    obtain ⟨x, rfl⟩ := proj_surjective i y
    rw [← map_smul, hg, hg, map_smul]
  exact ⟨i, { g with map_smul' := hsmul }, DistribMulActionHom.ext hg⟩

/-! ### Homomorphisms to `μ₂` -/

/-- **`Hom(u_{E/F,n}, μ₂)^Γ` has two elements when `n` and `[E : F]` are even.** -/
theorem natCard_hom_level_kummerCoeff_two (i : Index F) (hi : 2 ∣ i.exponent)
    (hE : 2 ∣ Module.finrank F i.field) :
    Nat.card (Level i →+[AbsoluteGaloisGroup F] KummerCoeff F 2) = 2 := by
  have hn : IsUnit (i.exponent : F) := i.natCast_exponent_ne_zero.isUnit
  have h2 : Nat.card (KummerCoeff F 2) = 2 :=
    natCard_kummerCoeff (isUnit_of_dvd_unit (Nat.cast_dvd_cast hi) hn)
  have hcard : Nat.card (InternalHom (AbsoluteGaloisGroup F) (KummerCoeff F i.exponent)
      (KummerCoeff F 2)) = 2 :=
    (InternalHom.natCard_of_addEquiv_zmod_left _ (kummerCoeffAddEquivZMod hn) fun x =>
      addOrderOf_dvd_iff_nsmul_eq_zero.1 ((addOrderOf_dvd_natCard x).trans (h2.dvd.trans hi))).trans
        h2
  have htriv := smul_eq_self_of_natCard_eq_two (G := AbsoluteGaloisGroup F) hcard
  -- the norm of `E / F` is multiplication by `[E : F]` on `Hom(μ_n, μ₂)`, hence zero
  have hker : (explicitCor0 (AbsoluteGaloisGroup F) (InternalHom (AbsoluteGaloisGroup F)
      (KummerCoeff F i.exponent) (KummerCoeff F 2)) i.subgroup).ker = ⊤ := by
    refine (AddSubgroup.eq_top_iff' _).2 fun φ => AddMonoidHom.mem_ker.2 <| Subtype.ext ?_
    rw [coe_explicitCor0_of_smul_eq_self _ _ _ htriv,
      ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 ((addOrderOf_dvd_natCard _).trans (hcard.dvd.trans hE))
  rw [← Nat.card_congr InternalHom.fixedPointsEquiv, Nat.card_congr (levelHomEquiv _ i).toEquiv,
    hker, AddSubgroup.card_top,
    H0_eq_top_of_smul_eq_self (G := i.subgroup) fun σ φ => htriv σ φ, AddSubgroup.card_top, hcard]

/-- **There are exactly two continuous equivariant homomorphisms `u → μ₂`** when `F` has
characteristic different from two and a finite Galois extension of even degree. -/
theorem natCard_hom_kummerCoeff_two (h2 : (2 : F) ≠ 0)
    (E : FiniteGaloisIntermediateField F (SeparableClosure F)) (hE : 2 ∣ Module.finrank F E) :
    Nat.card {f : KalethaGroup F →+[AbsoluteGaloisGroup F] KummerCoeff F 2 // Continuous f} =
      2 := by
  let i : Index F := ⟨E, 2, mod_cast h2⟩
  let r (g : Level i →+[AbsoluteGaloisGroup F] KummerCoeff F 2) :
      {f : KalethaGroup F →+[AbsoluteGaloisGroup F] KummerCoeff F 2 // Continuous f} :=
    ⟨g.comp (proj i), (continuous_of_discreteTopology (f := g)).comp (continuous_proj i)⟩
  have hi := natCard_hom_level_kummerCoeff_two i dvd_rfl hE
  refine (Nat.card_congr (Equiv.ofBijective r ⟨fun g g' h => ?_, fun ⟨f, hf⟩ => ?_⟩)).symm.trans hi
  · refine DistribMulActionHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := proj_surjective i y
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  -- `f` factors through a level above `i`, all of whose homomorphisms to `μ₂` come from level `i`.
  · obtain ⟨j, g, rfl⟩ := exists_comp_proj_eq f hf
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hk : Nat.card (Level k →+[AbsoluteGaloisGroup F] KummerCoeff F 2) = 2 :=
      natCard_hom_level_kummerCoeff_two k hik.2 <| hE.trans <|
        IntermediateField.finrank_dvd_of_le_right hik.1
    have : Finite (Level k →+[AbsoluteGaloisGroup F] KummerCoeff F 2) :=
      Nat.finite_of_card_ne_zero (by rw [hk]; exact two_ne_zero)
    have hinj : Function.Injective fun g : Level i →+[AbsoluteGaloisGroup F] KummerCoeff F 2 =>
        g.comp (transition hik) := fun g g' h => DistribMulActionHom.ext fun y => by
      obtain ⟨x, rfl⟩ := transition_surjective hik y
      exact DFunLike.congr_fun h x
    obtain ⟨g₀, hg₀⟩ := (hinj.bijective_of_nat_card_le (hk.trans hi.symm).le).2
      (g.comp (transition hjk))
    refine ⟨g₀, Subtype.ext <| DistribMulActionHom.ext fun x => ?_⟩
    simpa only [r, DistribMulActionHom.comp_apply, transition_proj] using
      DFunLike.congr_fun hg₀ (proj k x)

end TauCeti.KalethaGroup
