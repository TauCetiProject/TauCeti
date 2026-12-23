/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.UniformVanishing
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Restriction
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.QuotientMap
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.NormalClosure
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Cohomology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Finiteness
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# Uniform vanishing of cocycles of bounded exponent on `G_{K,S}`

Let `K` be a number field, `Ω` a normal extension of `K`, such as a separable closure, and `S` a
finite set of finite places of `K`. For an open subgroup `U` of `G_{K,S}` and `m ≠ 0` there is one
open normal subgroup `N ≤ U` of `G_{K,S}` such that, for every discrete `G_{K,S}`-module `B` killed
by `m` on which `U` acts trivially, every continuous `1`-cocycle `G_{K,S} → B` vanishes on `N`, and
is therefore constant on the cosets of `N`
(`TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_mem_Z1`).

The finiteness input is Hermite's theorem in the form
`TauCeti.RestrictedRamification.finite_continuousMonoidHom`: the open subgroup `U` has only
finitely many continuous homomorphisms to `ℤ/m`. The uniformity argument is the abstract one of
`TauCeti.ContCohomology.exists_openNormalSubgroup_forall_mem_Z1`.

On `G_F = Gal(F^alg / F)` itself the same holds for the cocycles vanishing on the inertia above
the places outside `S`, read at the valuation subrings of `F^alg`
(`TauCeti.GaloisRep.inertiaAbove`), when `U` and that inertia act trivially on `B`
(`TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_mem_Z1_inertiaAbove`): the module
and the cocycle descend to `G_{F,S}`. It also holds for locally constant maps `z` with
`z (g * h) = z g + ρ g • z h` for any `ρ : G_F → A`, not necessarily multiplicative
(`TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_cocycle_eq_zero`), as `G_F` acts
through `ρ` on the span of the values of `z` (`TauCeti.cocycleRangeAction`).

This is the step that lets one count cocycles of `G_{K,S}` with values in all modules killed by
`m` at once, as functions on one finite quotient `G_{K,S} ⧸ N`.

## Main results

* `TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_mem_Z1`: one open normal
  subgroup `N ≤ U` on which every continuous `1`-cocycle with values in a discrete module killed
  by `m` and fixed by `U` vanishes.
* `TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_mem_Z1_inertiaAbove`,
  `TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_cocycle_eq_zero`: the same on
  `G_F`, for cocycles vanishing on the inertia above the places outside `S`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file `src/New/Congruences/Selmer/OneSystem.lean`, declaration
`New.Selmer.exists_openNormalSubgroup_forall_eq_zero`, which works on `Gal(Ω/E)` with cocycles
unramified outside `S` and takes its finiteness input from ideles; here the group is `G_{K,S}` and
the input is Hermite's theorem. The versions on `G_F` follow the statement of the source, with the
inertia of Tau Ceti's `inertiaAbove` and the proof through `G_{F,S}`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §4, Lemma 4.9.
-/

public section

open IsDedekindDomain

open scoped NumberField

namespace TauCeti.RestrictedRamification

universe u v

variable {K : Type*} {Ω : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Normal K Ω]

/-- **Uniform vanishing of cocycles of bounded exponent on `G_{K,S}`.** For an open subgroup `U` of
`G_{K,S}` and `m ≠ 0`, there is one open normal subgroup `N ≤ U` of `G_{K,S}` such that, for every
discrete `G_{K,S}`-module `B` killed by `m` on which `U` acts trivially, every continuous
`1`-cocycle `f : G_{K,S} → B` vanishes on `N` and satisfies `f (g * n) = f g` for `n ∈ N`. -/
theorem exists_openNormalSubgroup_forall_mem_Z1 (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : S.Finite) (U : OpenSubgroup (galoisGroupS K Ω S)) (m : ℕ) [NeZero m] :
    ∃ N : OpenNormalSubgroup (galoisGroupS K Ω S), N.toSubgroup ≤ U ∧
      ∀ (B : Type v) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
        [DistribMulAction (galoisGroupS K Ω S) B], (∀ b : B, m • b = 0) →
          (∀ u ∈ U, ∀ b : B, u • b = b) →
          ∀ f ∈ ContCohomology.Z1 (galoisGroupS K Ω S) B, ∀ n ∈ N, f n = 0 ∧ ∀ g, f (g * n) = f g :=
  have := finite_continuousMonoidHom S hS U.isOpen (Multiplicative (ZMod m))
  have : Finite (continuousZModDual m U) := inferInstanceAs (Finite (Additive _))
  ContCohomology.exists_openNormalSubgroup_forall_mem_Z1 (U := U.toSubgroup) U.isOpen m

section InertiaAbove

open ContCohomology

variable {F : Type u} [Field F] [NumberField F]

/-- **Uniform vanishing of cocycles unramified outside `S`.** For a finite set `S` of finite places
of `F`, an open normal subgroup `U` of `G_F` and `m ≠ 0`, there is one open normal subgroup
`N ≤ U` of `G_F` such that, for every discrete `G_F`-module `B` killed by `m` on which `U` and the
inertia above the places outside `S` act trivially, every continuous `1`-cocycle `G_F → B`
vanishing on the inertia above the places outside `S` vanishes on `N`. -/
theorem exists_openNormalSubgroup_forall_mem_Z1_inertiaAbove (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (U : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) (m : ℕ) [NeZero m] :
    ∃ N : OpenNormalSubgroup Gal(AlgebraicClosure F/F), N.toSubgroup ≤ U.toSubgroup ∧
      ∀ (B : Type v) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
        [DistribMulAction Gal(AlgebraicClosure F/F) B], (∀ b : B, m • b = 0) →
          (∀ u ∈ U, ∀ b : B, u • b = b) →
          (∀ g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ, ∀ b : B, g • b = b) →
          ∀ f ∈ Z1 Gal(AlgebraicClosure F/F) B,
            (∀ g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ, f g = 0) →
            ∀ n ∈ N, f n = 0 := by
  let G := Gal(AlgebraicClosure F/F)
  let r : G →ₜ* galoisGroupS F (AlgebraicClosure F) S := restrictionS F (AlgebraicClosure F) S
  have hr : Function.Surjective r := restrictionS_surjective F _ S
  have hq : Topology.IsQuotientMap r := isQuotientMap_restrictionS F _ S
  -- the image of `U` in `G_{F,S}` is open, and gives `N'` there
  let U' : OpenSubgroup (galoisGroupS F (AlgebraicClosure F) S) :=
    -- the carrier of `U.toSubgroup.map r.toMonoidHom` is the image `r '' U`
    ⟨U.toSubgroup.map r.toMonoidHom, isOpenMap_restrictionS F _ S _ U.isOpen⟩
  obtain ⟨N', -, hN'⟩ := exists_openNormalSubgroup_forall_mem_Z1 S hS U' m
  -- the inertia groups of the primes over places outside `S` lie in the inertia above `Sᶜ`
  have hs (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S)
      (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (hQ : Q.IsMaximal)
      (hQv : Q.under (𝓞 F) = v.asIdeal) :
      (GaloisRep.inertiaGroup F Q : Set (Field.absoluteGaloisGroup F)) ⊆
        GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ :=
    have := hQ.isPrime
    GaloisRep.inertiaGroup_subset_inertiaAbove Q (Set.mem_compl hv) hQv
  refine ⟨N'.comap r.toMonoidHom r.continuous ⊓ U, inf_le_right, ?_⟩
  intro B _ _ _ _ hm hU hI f hf hfI n hn
  -- `G_F` is by definition `Gal(F^alg / F)`, which acts on `B`
  let _ : MulAction (Field.absoluteGaloisGroup F) B := inferInstanceAs (MulAction G B)
  -- the kernel of `r` acts trivially, so `G_{F,S}` acts on `B`
  have hker : IsOpen ((MulAction.toPermHom G B).ker : Set G) :=
    Subgroup.isOpen_mono (fun u hu ↦ (MulAction.mem_ker_toPermHom_iff (G := G)).2 (hU u hu))
      U.isOpen
  have hIQ (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S)
      (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (hQ : Q.IsMaximal)
      (hQv : Q.under (𝓞 F) = v.asIdeal) (σ : G) (hσ : σ ∈ GaloisRep.inertiaGroup F Q) (b : B) :
      σ • b = b :=
    hI σ (hs v hv Q hQ hQv hσ) b
  let _ : DistribMulAction (galoisGroupS F (AlgebraicClosure F) S) B :=
    r.toMonoidHom.distribMulActionOfSurjective hr fun _ hg ↦
      smul_eq_self_of_restrictionS_eq_one hker hIQ hg
  have hsmul (g : G) (b : B) : r.toMonoidHom g • b = g • b :=
    MonoidHom.smul_distribMulActionOfSurjective _ hr _ g b
  -- `f` vanishes on the kernel of `r`, so it descends to `G_{F,S}`
  have hz (g : G) (hg : r g = 1) : f g = 0 :=
    apply_eq_zero_of_restrictionS_eq_one (mem_Z1_iff.1 hf).2 (mem_Z1_iff.1 hf).1 hIQ
      (fun v hv Q hQ hQv σ hσ ↦ hfI σ (hs v hv Q hQ hQv hσ)) hg
  -- the descended cocycle vanishes on `N'`
  have hU' (u : galoisGroupS F (AlgebraicClosure F) S) (hu : u ∈ U') (b : B) : u • b = b := by
    obtain ⟨u₀, hu₀, rfl⟩ := Subgroup.mem_map.1 hu
    rw [hsmul, hU u₀ hu₀]
  have h0 := (hN' B hm hU' _ (descendZ1Along hq hsmul ⟨f, hf⟩ hz).property (r n) hn.1).1
  rwa [descendZ1Along_apply] at h0

/-- **Uniform vanishing, for maps with a cocycle identity.** For a finite set `S` of finite places
of `F`, an open normal subgroup `U` of `G_F` and `m ≠ 0`, there is one open normal subgroup
`N ≤ U` of `G_F` such that, for every ring `A`, every `A`-module `B` killed by `m` and every
`ρ : G_F → A` acting trivially on `B` at the elements of `U` and of the inertia above the places
outside `S`, every locally constant `z : G_F → B` with `z (g * h) = z g + ρ g • z h` that vanishes
on the inertia above the places outside `S` vanishes on `N`. The map `ρ` need not be
multiplicative. -/
theorem exists_openNormalSubgroup_forall_cocycle_eq_zero (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (U : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) (m : ℕ) [NeZero m] :
    ∃ N : OpenNormalSubgroup Gal(AlgebraicClosure F/F), N.toSubgroup ≤ U.toSubgroup ∧
      ∀ (A : Type*) [Ring A] (B : Type v) [AddCommGroup B] [Module A B], (∀ b : B, m • b = 0) →
        ∀ ρ : Gal(AlgebraicClosure F/F) → A, (∀ u ∈ U, ∀ b : B, ρ u • b = b) →
          (∀ g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ, ∀ b : B, ρ g • b = b) →
          ∀ z : Gal(AlgebraicClosure F/F) → B, IsLocallyConstant z →
            (∀ g h, z (g * h) = z g + ρ g • z h) →
            (∀ g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ, z g = 0) →
            ∀ n ∈ N, z n = 0 := by
  obtain ⟨N, hNU, hN⟩ := exists_openNormalSubgroup_forall_mem_Z1_inertiaAbove.{u, v} S hS U m
  refine ⟨N, hNU, fun A _ B _ _ hm ρ hU hI z hzc hz hzI n hn ↦ ?_⟩
  -- `z` is a continuous cocycle with values in the span `W` of its values, a discrete module on
  -- which `g` acts as `ρ g`
  let W := Submodule.span ℤ (Set.range z)
  have hρ1 (b : B) : ρ 1 • b = b := hU 1 (one_mem U) b
  let _ : DistribMulAction Gal(AlgebraicClosure F/F) W := cocycleRangeAction ρ z hρ1 hz
  have hsmul (g : Gal(AlgebraicClosure F/F)) (w : W) : ((g • w : W) : B) = ρ g • (w : B) :=
    coe_smul_cocycleRangeAction hρ1 hz g w
  let _ : TopologicalSpace W := ⊥
  have : DiscreteTopology W := ⟨rfl⟩
  let f : Gal(AlgebraicClosure F/F) → W := fun g ↦ ⟨z g, Submodule.subset_span ⟨g, rfl⟩⟩
  have hf : f ∈ Z1 Gal(AlgebraicClosure F/F) W := mem_Z1_iff.2
    ⟨(IsLocallyConstant.desc f Subtype.val hzc Subtype.val_injective).continuous,
      fun g h ↦ Subtype.ext (by rw [Submodule.coe_add, hsmul]; exact (hz g h).trans (add_comm _ _))⟩
  have h0 := hN W (fun w ↦ Subtype.ext (hm w)) (fun u hu w ↦ Subtype.ext ((hsmul u w).trans
    (hU u hu w))) (fun g hg w ↦ Subtype.ext ((hsmul g w).trans (hI g hg w))) f hf
    (fun g hg ↦ Subtype.ext (hzI g hg)) n hn
  exact congrArg Subtype.val h0

end InertiaAbove

end TauCeti.RestrictedRamification
