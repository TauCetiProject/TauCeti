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
`z (g * h) = z g + ρ g • z h` for any `ρ : G_F → A` with `ρ 1 = 1`, not necessarily multiplicative
(`TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_cocycle_eq_zero`), as `G_F` acts
through `ρ` on the span of the values of `z`.

This is the step that lets one count cocycles of `G_{K,S}` with values in all modules killed by
`m` at once, as functions on one finite quotient `G_{K,S} ⧸ N`.

## Main results

* `TauCeti.RestrictedRamification.exists_openNormalSubgroup_forall_mem_Z1`: one open normal
  subgroup `N ≤ U` on which every continuous `1`-cocycle with values in a discrete module killed
  by `m` and fixed by `U` vanishes.
* `TauCeti.RestrictedRamification.inertiaGroup_subset_inertiaAbove`: the inertia group of a prime
  of the integral closure of `𝓞 F` in `F^alg` above a place outside `S` lies in the inertia above
  the places outside `S`.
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

/-- The inertia group of a prime of the integral closure of `𝓞 F` in `F^alg` over a place outside
`S` lies in the inertia above the places outside `S`. -/
theorem inertiaGroup_subset_inertiaAbove {S : Set (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) [Q.IsPrime]
    (hQv : Q.under (𝓞 F) = v.asIdeal) :
    ∀ σ ∈ GaloisRep.inertiaGroup F Q, σ ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ := by
  have hcen : (Q.valuationSubringAtPrime (AlgebraicClosure F)).IsCenteredAt v.asIdeal :=
    hQv ▸ Ideal.isCenteredAt_valuationSubringAtPrime.under
  intro σ hσ
  rw [GaloisRep.inertiaGroup_eq_map_inertiaSubgroup Q] at hσ
  exact GaloisRep.map_inertiaSubgroup_subset_inertiaAbove hv hcen hσ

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
    ⟨U.toSubgroup.map r.toMonoidHom, by
      change IsOpen (r.toMonoidHom '' (U : Set G))
      exact isOpenMap_restrictionS F _ S _ U.isOpen⟩
  obtain ⟨N', -, hN'⟩ := exists_openNormalSubgroup_forall_mem_Z1 S hS U' m
  -- the inertia groups of the primes over places outside `S`
  let s : Set G := {σ | ∃ v ∉ S, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)),
    Q.IsMaximal ∧ Q.under (𝓞 F) = v.asIdeal ∧ σ ∈ GaloisRep.inertiaGroup F Q}
  have hs : s ⊆ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ := by
    rintro σ ⟨v, hv, Q, hQ, hQv, hσ⟩
    have := hQ.isPrime
    exact inertiaGroup_subset_inertiaAbove hv Q hQv _ hσ
  have hK := fixingSubgroup_maxUnramifiedOutside_le (Subgroup.isClosed_topologicalClosure _)
    fun v hv Q hQ hQv σ hσ ↦ (Subgroup.normalClosure s).le_topologicalClosure
      (Subgroup.subset_normalClosure ⟨v, hv, Q, hQ, hQv, hσ⟩)
  refine ⟨⟨⟨N'.toSubgroup.comap r.toMonoidHom ⊓ U.toSubgroup, by
    change IsOpen (r.toMonoidHom ⁻¹'
      ((N'.toSubgroup : Subgroup _) : Set (galoisGroupS F (AlgebraicClosure F) S)) ∩ (U : Set G))
    exact (N'.isOpen.preimage r.continuous).inter U.isOpen⟩, inferInstance⟩, inf_le_right, ?_⟩
  intro B _ _ _ _ hm hU hI f hf hfI n hn
  -- the kernel of `r` acts trivially, so `G_{F,S}` acts on `B`
  have hker : IsOpen ((MulAction.toPermHom G B).ker : Set G) :=
    Subgroup.isOpen_mono (fun u hu ↦ (MulAction.mem_ker_toPermHom_iff (G := G)).2 (hU u hu))
      U.isOpen
  have hK' : (maxUnramifiedOutside F (AlgebraicClosure F) S).fixingSubgroup ≤
      (MulAction.toPermHom G B).ker :=
    fixingSubgroup_maxUnramifiedOutside_le (Subgroup.isClosed_of_isOpen (G := G) _ hker)
      fun v hv Q hQ hQv σ hσ ↦ (MulAction.mem_ker_toPermHom_iff (G := G)).2
        (hI σ (hs ⟨v, hv, Q, hQ, hQv, hσ⟩))
  let _ : DistribMulAction (galoisGroupS F (AlgebraicClosure F) S) B :=
    r.toMonoidHom.distribMulActionOfSurjective hr fun g hg ↦
      (MulAction.mem_ker_toPermHom_iff (G := G)).1 (hK' ((restrictionS_eq_one_iff F _ S).1 hg))
  have hsmul (g : G) (b : B) : r g • b = g • b :=
    MonoidHom.smul_distribMulActionOfSurjective _ hr _ g b
  -- `f` vanishes on the closed normal subgroup generated by `s`, hence on the kernel of `r`
  have hsz := (mem_Z1_iff.1 hf).2.topologicalClosure_normalClosure_le_zeroLocus
    (mem_Z1_iff.1 hf).1 (s := s) (fun a ha ↦ hI a (hs ha)) fun σ hσ ↦ hfI σ (hs hσ)
  have hz (g : G) (hg : r g = 1) : f g = 0 :=
    (groupCohomology.mem_zeroLocus _).1 (hsz (hK ((restrictionS_eq_one_iff F _ S).1 hg)))
  -- the descended cocycle vanishes on `N'`
  have hU' (u : galoisGroupS F (AlgebraicClosure F) S) (hu : u ∈ U') (b : B) : u • b = b := by
    obtain ⟨u₀, hu₀, rfl⟩ := Subgroup.mem_map.1 hu
    change r u₀ • b = b
    rw [hsmul, hU u₀ hu₀]
  have h0 := (hN' B hm hU' _ (descendZ1Along hq hsmul ⟨f, hf⟩ hz).property (r n) hn.1).1
  rwa [descendZ1Along_apply] at h0

/-- The values of a map `z : G → B` satisfying the cocycle identity for any `ρ : G → A` with
`ρ 1 = 1` span an additive subgroup on which `g ↦ ρ g` acts: `ρ (g * h)` acts there as
`ρ g ∘ ρ h`. -/
@[instance_reducible]
private noncomputable def cocycleRangeAction {G A B : Type*} [Monoid G] [Ring A] [AddCommGroup B]
    [Module A B] (ρ : G → A) (hρ : ρ 1 = 1) (z : G → B)
    (hz : ∀ g h, z (g * h) = z g + ρ g • z h) :
    DistribMulAction G (AddSubgroup.closure (Set.range z)) :=
  have hmem (g : G) (w : B) (hw : w ∈ AddSubgroup.closure (Set.range z)) :
      ρ g • w ∈ AddSubgroup.closure (Set.range z) := by
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨h, rfl⟩ := hw
      rw [show ρ g • z h = z (g * h) - z g by rw [hz]; abel]
      exact sub_mem (AddSubgroup.subset_closure ⟨_, rfl⟩) (AddSubgroup.subset_closure ⟨_, rfl⟩)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [smul_add]; exact add_mem h₁ h₂
    | neg _ _ h => rw [smul_neg]; exact neg_mem h
  have hmul (g h : G) (w : B) (hw : w ∈ AddSubgroup.closure (Set.range z)) :
      ρ (g * h) • w = ρ g • ρ h • w := by
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      have h₁ := hz (g * h) k
      have h₂ := hz g (h * k)
      have h₃ := hz g h
      have h₄ := hz h k
      rw [mul_assoc] at h₁
      rw [h₄, smul_add] at h₂
      rw [h₂, h₃] at h₁
      rw [← add_assoc] at h₁
      exact (add_left_cancel h₁).symm
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [smul_add, h₁, h₂, smul_add, smul_add]
    | neg _ _ h => rw [smul_neg, h, smul_neg, smul_neg]
  { smul g w := ⟨ρ g • w, hmem g w w.property⟩
    one_smul w := Subtype.ext (show ρ 1 • (w : B) = w by rw [hρ, one_smul])
    mul_smul g h w := Subtype.ext (hmul g h w w.property)
    smul_zero g := Subtype.ext (smul_zero _)
    smul_add g w w' := Subtype.ext (smul_add _ _ _) }

/-- **Uniform vanishing, for maps with a cocycle identity.** For a finite set `S` of finite places
of `F`, an open normal subgroup `U` of `G_F` and `m ≠ 0`, there is one open normal subgroup
`N ≤ U` of `G_F` such that, for every ring `A`, every `A`-module `B` killed by `m` and every
`ρ : G_F → A` with `ρ 1 = 1` acting trivially on `B` at the elements of `U` and of the inertia
above the places outside `S`, every locally constant `z : G_F → B` with
`z (g * h) = z g + ρ g • z h` that vanishes on the inertia above the places outside `S` vanishes on
`N`. The map `ρ` need not be multiplicative. -/
theorem exists_openNormalSubgroup_forall_cocycle_eq_zero (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (U : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) (m : ℕ) [NeZero m] :
    ∃ N : OpenNormalSubgroup Gal(AlgebraicClosure F/F), N.toSubgroup ≤ U.toSubgroup ∧
      ∀ (A : Type*) [Ring A] (B : Type v) [AddCommGroup B] [Module A B], (∀ b : B, m • b = 0) →
        ∀ ρ : Gal(AlgebraicClosure F/F) → A, ρ 1 = 1 → (∀ u ∈ U, ∀ b : B, ρ u • b = b) →
          (∀ g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ, ∀ b : B, ρ g • b = b) →
          ∀ z : Gal(AlgebraicClosure F/F) → B, IsLocallyConstant z →
            (∀ g h, z (g * h) = z g + ρ g • z h) →
            (∀ g ∈ GaloisRep.inertiaAbove F (AlgebraicClosure F) Sᶜ, z g = 0) →
            ∀ n ∈ N, z n = 0 := by
  obtain ⟨N, hNU, hN⟩ := exists_openNormalSubgroup_forall_mem_Z1_inertiaAbove.{u, v} S hS U m
  refine ⟨N, hNU, fun A _ B _ _ hm ρ hρ hU hI z hzc hz hzI n hn ↦ ?_⟩
  -- `z` is a continuous cocycle with values in the span `W` of its values, a discrete module
  let W := AddSubgroup.closure (Set.range z)
  let _ : DistribMulAction Gal(AlgebraicClosure F/F) W := cocycleRangeAction ρ hρ z hz
  let _ : TopologicalSpace W := ⊥
  have : DiscreteTopology W := ⟨rfl⟩
  let f : Gal(AlgebraicClosure F/F) → W := fun g ↦ ⟨z g, AddSubgroup.subset_closure ⟨g, rfl⟩⟩
  have hf : f ∈ Z1 Gal(AlgebraicClosure F/F) W := mem_Z1_iff.2
    ⟨(IsLocallyConstant.desc f Subtype.val hzc Subtype.val_injective).continuous,
      fun g h ↦ Subtype.ext (show z (g * h) = ρ g • z h + z g by rw [hz, add_comm])⟩
  have h0 := hN W (fun w ↦ Subtype.ext (hm w)) (fun u hu w ↦ Subtype.ext (hU u hu w))
    (fun g hg w ↦ Subtype.ext (hI g hg w)) f hf (fun g hg ↦ Subtype.ext (hzI g hg)) n hn
  exact congrArg Subtype.val h0

end InertiaAbove

end TauCeti.RestrictedRamification
