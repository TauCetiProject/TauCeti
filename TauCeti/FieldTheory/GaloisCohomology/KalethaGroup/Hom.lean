/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient.Reciprocity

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

As an example, there are exactly `m` continuous equivariant homomorphisms `u → μ_m` as soon as `m`
is invertible in `F` and `F` has a finite Galois extension of degree divisible by `m`. For instance
there are two homomorphisms `u → μ₂` for a `p`-adic field and for the real numbers.

## Main definitions

* `TauCeti.KalethaGroup.levelHomEquiv`: Kaletha's formula (3.3).
* `TauCeti.KalethaGroup.levelNorm`: the map `u_{E/F,n} → μ_n` that the norm `Res_{E/F} μ_n → μ_n`
  induces, for `n ∣ [E : F]`.

## Main results

* `TauCeti.KalethaGroup.levelHomEquiv_precomp_transition` and
  `TauCeti.KalethaGroup.levelHomEquiv_postcomp`: naturality of (3.3) in the level and in `Z`.
* `TauCeti.KalethaGroup.exists_comp_proj_eq`: a continuous equivariant homomorphism from `u` to a
  discrete module factors through a finite level.
* `TauCeti.KalethaGroup.natCard_hom_level_kummerCoeff`: there are `m` equivariant homomorphisms
  `u_{E/F,n} → μ_m` when `m` divides `n` and `[E : F]`.
* `TauCeti.KalethaGroup.natCard_hom_kummerCoeff`: there are `m` continuous equivariant homomorphisms
  `u → μ_m` when `m ≠ 0` in `F` and `F` has a finite Galois extension of degree divisible by `m`.
* `TauCeti.KalethaGroup.levelNorm_transition`: the norms are compatible with the transition maps.
* `TauCeti.KalethaGroup.exists_zsmul_levelNorm_eq`: every equivariant map `u_{E/F,n} → μ_n` is a
  multiple of the norm.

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
  rw [Level.single_apply]
  exact CoindQuotient.invariantHomEquiv_apply _ ψ ζ

/-- The homomorphism `u_{E/F,n} → Z` attached to a `Γ_E`-equivariant `φ : μ_n → Z` of norm zero
takes the class of `f` to `∑ x, x • φ (f x⁻¹)`, over `x : Γ ⧸ Γ_E`. -/
@[simp]
theorem levelHomEquiv_symm_apply_mk (i : Index F)
    (φ : (explicitCor0 (AbsoluteGaloisGroup F)
      (InternalHom (AbsoluteGaloisGroup F) (KummerCoeff F i.exponent) N) i.subgroup).ker)
    (f : DiscreteCoind (AbsoluteGaloisGroup F) i.subgroup (KummerCoeff F i.exponent)) :
    ((levelHomEquiv N i).symm φ).val.toAddMonoidHom (CoindQuotient.mk _ _ _ f) =
      ∑ x : AbsoluteGaloisGroup F ⧸ i.subgroup,
        x.out • φ.val.val.toAddMonoidHom (f x.out⁻¹) :=
  CoindQuotient.invariantHomEquiv_symm_apply_mk _ φ f

/-- The homomorphism `u_{E/F,n} → Z` attached to a `Γ_E`-equivariant `φ : μ_n → Z` of norm zero
takes the class of the coinduced function supported on `Γ_E * g` with value `ζ` at `g` to
`g⁻¹ • φ ζ`. -/
@[simp]
theorem levelHomEquiv_symm_apply_single (i : Index F)
    (φ : (explicitCor0 (AbsoluteGaloisGroup F)
      (InternalHom (AbsoluteGaloisGroup F) (KummerCoeff F i.exponent) N) i.subgroup).ker)
    (g : AbsoluteGaloisGroup F) (ζ : KummerCoeff F i.exponent) :
    ((levelHomEquiv N i).symm φ).val.toAddMonoidHom (Level.single i g ζ) =
      g⁻¹ • φ.val.val.toAddMonoidHom ζ := by
  rw [Level.single_apply]
  exact CoindQuotient.invariantHomEquiv_symm_apply_mk_single _ φ g ζ

/-- **Naturality of (3.3) in the level**: composition with the transition map
`u_{E'/F,n'} → u_{E/F,n}` corresponds to composition with the power map `μ_{n'} → μ_n`. -/
theorem levelHomEquiv_precomp_transition {i j : Index F} (h : i ≤ j)
    (ψ : H0 (AbsoluteGaloisGroup F) (InternalHom (AbsoluteGaloisGroup F) (Level i) N)) :
    (levelHomEquiv N j (explicitCoeff0 _ _
        (InternalHom.precomp _ (transition h)) ψ)).val.val.toAddMonoidHom =
      (levelHomEquiv N i ψ).val.val.toAddMonoidHom.comp
        (kummerCoeffPow F h.2 : KummerCoeff F j.exponent →+ KummerCoeff F i.exponent) := by
  rw [transition_eq_relativeTrace]
  exact CoindQuotient.invariantHomEquiv_precomp_relativeTrace j.isOpen_subgroup
    (Index.subgroup_le h) (kummerCoeffPow F h.2) ψ

/-- **Naturality of (3.3) in `Z`**: composition with an equivariant homomorphism `f : Z → Z'` on
both sides. -/
theorem levelHomEquiv_postcomp {N' : Type*} [AddCommGroup N']
    [DistribMulAction (AbsoluteGaloisGroup F) N'] (i : Index F) (f : N →+[AbsoluteGaloisGroup F] N')
    (ψ : H0 (AbsoluteGaloisGroup F) (InternalHom (AbsoluteGaloisGroup F) (Level i) N)) :
    (levelHomEquiv N' i (explicitCoeff0 _ _
        (InternalHom.postcomp _ f) ψ)).val.val.toAddMonoidHom =
      (f : N →+ N').comp (levelHomEquiv N i ψ).val.val.toAddMonoidHom :=
  CoindQuotient.invariantHomEquiv_postcomp i.isOpen_subgroup f ψ

end LevelHom

/-- **A continuous equivariant homomorphism from `u` to a discrete module factors through a finite
level.** -/
theorem exists_comp_proj_eq {A : Type*} [AddGroup A] [TopologicalSpace A] [DiscreteTopology A]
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

/-! ### Homomorphisms to `μ_m` -/

/-- **`Hom(u_{E/F,n}, μ_m)^Γ` has `m` elements when `m` divides `n` and `[E : F]`.** -/
theorem natCard_hom_level_kummerCoeff (i : Index F) {m : ℕ} (hi : m ∣ i.exponent)
    (hE : m ∣ Module.finrank F i.field) :
    Nat.card (Level i →+[AbsoluteGaloisGroup F] KummerCoeff F m) = m := by
  have hn : IsUnit (i.exponent : F) := i.natCast_exponent_ne_zero.isUnit
  have hm : Nat.card (KummerCoeff F m) = m :=
    natCard_kummerCoeff (isUnit_of_dvd_unit (Nat.cast_dvd_cast hi) hn)
  have hcard : Nat.card (InternalHom (AbsoluteGaloisGroup F) (KummerCoeff F i.exponent)
      (KummerCoeff F m)) = m :=
    (InternalHom.natCard_of_addEquiv_zmod_left _ (kummerCoeffAddEquivZMod hn) fun x =>
      addOrderOf_dvd_iff_nsmul_eq_zero.1 ((addOrderOf_dvd_natCard x).trans (hm.dvd.trans hi))).trans
        hm
  have htriv (σ : AbsoluteGaloisGroup F) (φ : InternalHom (AbsoluteGaloisGroup F)
      (KummerCoeff F i.exponent) (KummerCoeff F m)) : σ • φ = φ :=
    InternalHom.smul_eq_self_iff.2 (map_smul_kummerCoeff φ.toAddMonoidHom σ)
  -- the norm of `E / F` is multiplication by `[E : F]` on `Hom(μ_n, μ_m)`, hence zero
  have hker : (explicitCor0 (AbsoluteGaloisGroup F) (InternalHom (AbsoluteGaloisGroup F)
      (KummerCoeff F i.exponent) (KummerCoeff F m)) i.subgroup).ker = ⊤ := by
    refine (AddSubgroup.eq_top_iff' _).2 fun φ => AddMonoidHom.mem_ker.2 <| Subtype.ext ?_
    rw [coe_explicitCor0_of_smul_eq_self _ _ _ htriv,
      ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 ((addOrderOf_dvd_natCard _).trans (hcard.dvd.trans hE))
  rw [← Nat.card_congr InternalHom.fixedPointsEquiv, Nat.card_congr (levelHomEquiv _ i).toEquiv,
    hker, AddSubgroup.card_top,
    H0_eq_top_of_smul_eq_self (G := i.subgroup) fun σ φ => htriv σ φ, AddSubgroup.card_top, hcard]

/-- **There are exactly `m` continuous equivariant homomorphisms `u → μ_m`** when `m` is invertible
in `F` and `F` has a finite Galois extension of degree divisible by `m`. In particular there are two
homomorphisms `u → μ₂` when `F` has characteristic different from two and a finite Galois extension
of even degree. -/
theorem natCard_hom_kummerCoeff {m : ℕ} (hm : (m : F) ≠ 0)
    (E : FiniteGaloisIntermediateField F (SeparableClosure F)) (hE : m ∣ Module.finrank F E) :
    Nat.card {f : KalethaGroup F →+[AbsoluteGaloisGroup F] KummerCoeff F m // Continuous f} =
      m := by
  let i : Index F := ⟨E, m, hm⟩
  let r (g : Level i →+[AbsoluteGaloisGroup F] KummerCoeff F m) :
      {f : KalethaGroup F →+[AbsoluteGaloisGroup F] KummerCoeff F m // Continuous f} :=
    ⟨g.comp (proj i), (continuous_of_discreteTopology (f := g)).comp (continuous_proj i)⟩
  have hi := natCard_hom_level_kummerCoeff i dvd_rfl hE
  refine (Nat.card_congr (Equiv.ofBijective r ⟨fun g g' h => ?_, fun ⟨f, hf⟩ => ?_⟩)).symm.trans hi
  · refine DistribMulActionHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := proj_surjective i y
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  -- `f` factors through a level above `i`, all of whose homomorphisms to `μ_m` come from level `i`.
  · obtain ⟨j, g, rfl⟩ := exists_comp_proj_eq f hf
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hk : Nat.card (Level k →+[AbsoluteGaloisGroup F] KummerCoeff F m) = m :=
      natCard_hom_level_kummerCoeff k hik.2 <| hE.trans <|
        IntermediateField.finrank_dvd_of_le_right hik.1
    have : Finite (Level k →+[AbsoluteGaloisGroup F] KummerCoeff F m) :=
      Nat.finite_of_card_ne_zero (by rw [hk]; rintro rfl; exact hm Nat.cast_zero)
    have hinj : Function.Injective fun g : Level i →+[AbsoluteGaloisGroup F] KummerCoeff F m =>
        g.comp (transition hik) := fun g g' h => DistribMulActionHom.ext fun y => by
      obtain ⟨x, rfl⟩ := transition_surjective hik y
      exact DFunLike.congr_fun h x
    obtain ⟨g₀, hg₀⟩ := (hinj.bijective_of_nat_card_le (hk.trans hi.symm).le).2
      (g.comp (transition hjk))
    refine ⟨g₀, Subtype.ext <| DistribMulActionHom.ext fun x => ?_⟩
    simpa only [r, DistribMulActionHom.comp_apply, transition_proj] using
      DFunLike.congr_fun hg₀ (proj k x)

/-! ### The norm of a finite level -/

section Norm

/-- **The norm of a finite level**: if `n` divides `[E : F]`, the norm `Res_{E/F} μ_n → μ_n` is
trivial on `μ_n`, so it descends to `u_{E/F,n} = Res_{E/F} μ_n / μ_n`. -/
def levelNorm (i : Index F) (hi : i.exponent ∣ Module.finrank F i.field) :
    Level i →+[AbsoluteGaloisGroup F] KummerCoeff F i.exponent :=
  CoindQuotient.liftHom (DiscreteCoind.trace (AbsoluteGaloisGroup F) i.subgroup _) fun m => by
    obtain ⟨c, hc⟩ := hi
    have h : i.subgroup.index = i.exponent * c := by
      rw [← hc]
      exact (IntermediateField.finrank_eq_fixingSubgroup_index _ i.field.toIntermediateField).symm
    rw [DiscreteCoind.trace_unit, h, mul_comm, mul_nsmul, nsmul_additive_rootsOfUnity_eq_zero]

variable {i : Index F} (hi : i.exponent ∣ Module.finrank F i.field)

/-- The norm of the class of a coinduced function is its trace. -/
@[simp]
theorem levelNorm_mk (f : DiscreteCoind (AbsoluteGaloisGroup F) i.subgroup
    (KummerCoeff F i.exponent)) :
    levelNorm i hi (CoindQuotient.mk _ _ _ f) =
      DiscreteCoind.trace (AbsoluteGaloisGroup F) i.subgroup _ f :=
  CoindQuotient.liftHom_mk _ _ f

/-- The norm of the class of the coinduced function supported on `Γ_E * g` with value `ζ` at `g`
is `g⁻¹ ζ`. -/
@[simp]
theorem levelNorm_single (g : AbsoluteGaloisGroup F) (ζ : KummerCoeff F i.exponent) :
    levelNorm i hi (Level.single i g ζ) = g⁻¹ • ζ := by
  rw [Level.single_apply, levelNorm_mk, DiscreteCoind.trace_single]

/-- The norm of a finite level is surjective. -/
theorem levelNorm_surjective : Function.Surjective (levelNorm i hi) := fun ζ =>
  ⟨Level.single i 1 ζ, by rw [levelNorm_single, inv_one, one_smul]⟩

/-- The norms are compatible with the transition maps `u_{E'/F,n'} → u_{E/F,n}` and the power maps
`μ_{n'} → μ_n`. -/
@[simp]
theorem levelNorm_transition {j : Index F} (h : i ≤ j)
    (hj : j.exponent ∣ Module.finrank F j.field) (x : Level j) :
    levelNorm i hi (transition h x) = kummerCoeffPow F h.2 (levelNorm j hj x) := by
  have key : ((levelNorm i hi).comp (transition h) : Level j →+ KummerCoeff F i.exponent) =
      ((kummerCoeffPow F h.2).comp (levelNorm j hj) : Level j →+ KummerCoeff F i.exponent) :=
    CoindQuotient.addMonoidHom_ext_single j.isOpen_subgroup fun g ζ => by
      rw [← Level.single_apply]
      -- unfold the coercions to additive homomorphisms
      change levelNorm i hi (transition h (Level.single j g ζ)) =
        kummerCoeffPow F h.2 (levelNorm j hj (Level.single j g ζ))
      rw [transition_single, levelNorm_single, levelNorm_single, map_smul]
  exact DFunLike.congr_fun key x

/-- **Every equivariant map `u_{E/F,n} → μ_n` is a multiple of the norm**, for `n ∣ [E : F]`. -/
theorem exists_zsmul_levelNorm_eq
    (f : Level i →+[AbsoluteGaloisGroup F] KummerCoeff F i.exponent) :
    ∃ k : ℤ, ∀ x, f x = k • levelNorm i hi x := by
  have hc : IsAddCyclic (KummerCoeff F i.exponent) :=
    isAddCyclic_of_surjective _
      (kummerCoeffAddEquivZMod i.natCast_exponent_ne_zero.isUnit).symm.surjective
  obtain ⟨k, hk⟩ := AddMonoidHom.map_addCyclic
    ((f : Level i →+ KummerCoeff F i.exponent).comp (Level.single i 1))
  have key : (f : Level i →+ KummerCoeff F i.exponent) =
      k • (levelNorm i hi : Level i →+ KummerCoeff F i.exponent) :=
    CoindQuotient.addMonoidHom_ext_single i.isOpen_subgroup fun g ζ => by
      have hg : Level.single i g ζ = g⁻¹ • Level.single i 1 ζ := by
        rw [Level.smul_single, inv_inv, one_mul]
      rw [← Level.single_apply]
      -- unfold the coercions to additive homomorphisms
      change f (Level.single i g ζ) = k • levelNorm i hi (Level.single i g ζ)
      rw [levelNorm_single, hg, map_smul, smul_comm k]
      exact congrArg _ (hk ζ)
  exact ⟨k, DFunLike.congr_fun key⟩

end Norm

end TauCeti.KalethaGroup
