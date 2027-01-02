/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Restrict
public import TauCeti.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Regular.Flat

import TauCeti.RingTheory.Regular.Pair

/-!
# Extending sections of `M~` across a closed subset of depth at least two

Let `M` be a module over a commutative ring `R` and `U` an open subset of `Spec R`. If `a, b` is a
weakly `M`-regular sequence whose basic opens `D(a)` and `D(b)` lie in `U`, then every section of
`M~` over `U` comes from a unique element of `M`: the map `M → M~(U)` is bijective. This is the
algebraic Hartogs principle for `M~` on the affine scheme `Spec R`.

For a finite module `M` over a Noetherian ring, the hypothesis is implied by a condition at the
points outside `U`: if `depth M_p ≥ 2` for every prime `p ∉ U`, the vanishing ideal of the
complement of `U` contains a weakly `M`-regular sequence of length two
(`TauCeti.exists_isWeaklyRegular_of_le_depth_localizedModule`). So sections of `M~` extend
uniquely across a closed subset all of whose points have depth at least two (Stacks, Lemma 31.5.11
(0E9I), for the affine scheme `Spec R` and the quasi-coherent sheaf `M~`). For instance, for
`M = R = k[x, y]` it gives `Γ(𝔸² ∖ {0}, 𝒪) = k[x, y]`, since `k[x, y]_{(x, y)}` has depth two.

The proof is elementary. A section `s` over `U` restricts to fractions `x / aⁿ` on `D(a)` and
`y / bᵐ` on `D(b)`. Their agreement on `D(ab)` gives `bʲ x ∈ aⁿ M` for some `j`, so `x = aⁿ c`
because `b` is regular modulo `a`. Then `s` and `c` agree on `D(a)`, and since `a` is `M`-regular, a
section over `U` is determined by its restriction to `U ∩ D(a)`.

## Main results

* `TauCeti.AlgebraicGeometry.StructureSheaf.res_injective_of_isSMulRegular`: for an `M`-regular
  element `a`, a section of `M~` over `U` is determined by its restriction to any open `V ⊆ U`
  containing `U ∩ D(a)`.
* `TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_injective_of_isSMulRegular`: `M → M~(U)` is
  injective when `D(a) ⊆ U` for an `M`-regular `a`.
* `TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_isWeaklyRegular`: `M → M~(U)` is
  bijective when `D(a), D(b) ⊆ U` for a weakly `M`-regular sequence `a, b`.
* `TauCeti.AlgebraicGeometry.StructureSheaf.exists_isWeaklyRegular_basicOpen_le_of_two_le_depth`:
  for a finite module over a Noetherian ring with `depth M_p ≥ 2` at every prime `p ∉ U`, there
  is a weakly `M`-regular sequence `a, b` with `D(a), D(b) ⊆ U`.
* `TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_two_le_depth`: for a finite
  module over a Noetherian ring, `M → M~(U)` is bijective when `depth M_p ≥ 2` at every prime
  `p ∉ U`.
* `TauCeti.AlgebraicGeometry.tilde_toOpen_bijective_of_isWeaklyRegular`: the same for the sheaf `M~`
  on the scheme `Spec R`.
* `TauCeti.AlgebraicGeometry.tilde_toOpen_bijective_of_two_le_depth`: the same statement for the
  sheaf of modules `M~` on the scheme `Spec R`.
* `TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_iff`: restriction of sections of
  `Spec R` to `U` is bijective exactly when `R → 𝒪(U)` is, so the statements above for `M = R`
  describe sections of the scheme `Spec R`.
* `TauCeti.AlgebraicGeometry.isIso_appTop_pullback_fst_ι_of_isWeaklyRegular`: for a flat
  `R`-algebra `C` and `D(a), D(b) ⊆ U` with `a, b` weakly regular on `R`, global sections of
  `Spec C` do not change under restriction to the preimage of `U`.

## References

* [Stacks Project, Lemma 31.5.11](https://stacks.math.columbia.edu/tag/0E9I).
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace IsLocalRing RingTheory.Sequence Pointwise
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.StructureSheaf
open PrimeSpectrum (basicOpen)

namespace TauCeti.AlgebraicGeometry

namespace StructureSheaf

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- Let `a` be `M`-regular. A section of `M~` over `U` vanishing at every point of `U ∩ D(a)`
vanishes. -/
private lemma eq_zero_of_isSMulRegular {U : Opens (PrimeSpectrum.Top R)} {a : R}
    (ha : IsSMulRegular M a) (s : (structureSheafInType R M).obj.obj (op U))
    (hs : ∀ x : U, x.val ∈ basicOpen a → s.val x = 0) : s = 0 := by
  refine Subtype.ext (funext fun x ↦ ?_)
  -- Near `x`, the section `s` is a fraction `z / g`.
  obtain ⟨g, hxg, i, z, hz⟩ := exists_const U s x.val x.property
  have hval (y : PrimeSpectrum.Top R) (hy : y ∈ basicOpen g) :
      s.val ⟨y, i hy⟩ = LocalizedModule.mk z ⟨g, hy⟩ :=
    (congrArg (fun t ↦ t.val ⟨y, hy⟩) hz).symm
  -- The fraction `z / g` vanishes on `D(g a)`, so `(g a)ᵏ z = 0`, hence `gᵏ z = 0`.
  have hzero : toOpenₗ R M (basicOpen (g * a)) z = 0 := by
    refine Subtype.ext (funext fun y ↦ ?_)
    obtain ⟨hyg, hya⟩ : y.val ∈ basicOpen g ∧ y.val ∈ basicOpen a := by
      simpa [PrimeSpectrum.basicOpen_mul] using y.property
    have hy0 := (hval y.val hyg).symm.trans (hs ⟨y.val, i hyg⟩ hya)
    rw [← LocalizedModule.zero_mk ⟨g, hyg⟩, LocalizedModule.mk_eq] at hy0
    obtain ⟨u, hu⟩ := hy0
    -- A section of `M~` is a family of fractions, and `toOpenₗ` sends `z` to the family `z / 1`;
    -- `change` evaluates both sides at `y`.
    change LocalizedModule.mk z 1 = 0
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    exact ⟨u * ⟨g, hyg⟩, by simpa [mul_smul] using hu⟩
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (.powers (g * a))
    (toOpenₗ R M (basicOpen (g * a)))).1 hzero
  have hgk : g ^ k • z = 0 :=
    (ha.pow k).right_eq_zero_of_smul (by rw [smul_smul, ← mul_pow, mul_comm]; exact hk)
  rw [hval x.val hxg]
  refine (LocalizedModule.mk_eq.2 ⟨⟨g ^ k, x.val.asIdeal.primeCompl.pow_mem hxg k⟩, ?_⟩).trans
    (LocalizedModule.zero_mk 1)
  simp [hgk]

/-- Let `a` be `M`-regular and `V ⊆ U` opens of `Spec R` with `U ∩ D(a) ⊆ V`. A section of `M~`
over `U` is determined by its restriction to `V`. -/
theorem res_injective_of_isSMulRegular {U V : Opens (PrimeSpectrum.Top R)} (hVU : V ≤ U) {a : R}
    (ha : IsSMulRegular M a) (haV : U ⊓ basicOpen a ≤ V) :
    Function.Injective ((structureSheafInType R M).obj.map (homOfLE hVU).op) := by
  intro s t hst
  rw [← sub_eq_zero]
  refine eq_zero_of_isSMulRegular ha (s - t) fun x hx ↦ ?_
  have := congrArg (fun r ↦ r.val ⟨x.val, haV ⟨x.property, hx⟩⟩) hst
  exact sub_eq_zero.2 this

/-- Let `a` be `M`-regular. If `D(a) ⊆ U`, then `M → M~(U)` is injective. -/
theorem toOpenₗ_injective_of_isSMulRegular {U : Opens (PrimeSpectrum.Top R)} {a : R}
    (ha : IsSMulRegular M a) (haU : basicOpen a ≤ U) : Function.Injective (toOpenₗ R M U) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm ↦ ?_
  have hres : toOpenₗ R M (basicOpen a) m = 0 :=
    congrArg ((structureSheafInType R M).obj.map (homOfLE haU).op) hm
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalizedModule.eq_zero_iff (.powers a) (toOpenₗ R M (basicOpen a))).1 hres
  exact (ha.pow k).right_eq_zero_of_smul hk

/-- **Algebraic Hartogs principle.** Let `a, b` be a weakly `M`-regular sequence. If `D(a)` and
`D(b)` lie in the open subset `U` of `Spec R`, then `M → M~(U)` is bijective: every section of `M~`
over `U` comes from a unique element of `M`. -/
theorem toOpenₗ_bijective_of_isWeaklyRegular {U : Opens (PrimeSpectrum.Top R)} {a b : R}
    (h : IsWeaklyRegular M [a, b]) (haU : basicOpen a ≤ U) (hbU : basicOpen b ≤ U) :
    Function.Bijective (toOpenₗ R M U) := by
  have ha : IsSMulRegular M a := ((isWeaklyRegular_cons_iff M a [b]).1 h).1
  refine ⟨toOpenₗ_injective_of_isSMulRegular ha haU, fun s ↦ ?_⟩
  -- On `D(a)` and `D(b)` the section `s` is a fraction `x / aⁿ`, respectively `y / bᵐ`.
  obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := IsLocalizedModule.surj (.powers a)
    (toOpenₗ R M (basicOpen a)) ((structureSheafInType R M).obj.map (homOfLE haU).op s)
  obtain ⟨⟨y, _, m, rfl⟩, hy⟩ := IsLocalizedModule.surj (.powers b)
    (toOpenₗ R M (basicOpen b)) ((structureSheafInType R M).obj.map (homOfLE hbU).op s)
  have hxp (p : PrimeSpectrum.Top R) (hp : p ∈ basicOpen a) :
      a ^ n • s.val ⟨p, haU hp⟩ = LocalizedModule.mk x 1 :=
    congrArg (fun t ↦ t.val ⟨p, hp⟩) hx
  have hyp (p : PrimeSpectrum.Top R) (hp : p ∈ basicOpen b) :
      b ^ m • s.val ⟨p, hbU hp⟩ = LocalizedModule.mk y 1 :=
    congrArg (fun t ↦ t.val ⟨p, hp⟩) hy
  -- The two fractions agree on `D(ab)`, so `(ab)ᵏ (bᵐ x - aⁿ y) = 0`.
  have hab : toOpenₗ R M (basicOpen (a * b)) (b ^ m • x - a ^ n • y) = 0 := by
    refine Subtype.ext (funext fun p ↦ ?_)
    obtain ⟨hpa, hpb⟩ : p.val ∈ basicOpen a ∧ p.val ∈ basicOpen b := by
      simpa [PrimeSpectrum.basicOpen_mul] using p.property
    -- Evaluate the section `toOpenₗ (bᵐ x - aⁿ y)`, the family of fractions `(bᵐ x - aⁿ y) / 1`,
    -- at `p`.
    change LocalizedModule.mk (b ^ m • x - a ^ n • y) 1 = 0
    rw [← LocalizedModule.mkLinearMap_apply, map_sub, map_smul, map_smul,
      LocalizedModule.mkLinearMap_apply, LocalizedModule.mkLinearMap_apply, ← hxp p.val hpa,
      ← hyp p.val hpb]
    exact sub_eq_zero.2 (smul_comm _ _ _)
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalizedModule.eq_zero_iff (.powers (a * b)) (toOpenₗ R M (basicOpen (a * b)))).1 hab
  -- Cancelling `aᵏ` gives `bᵏ⁺ᵐ x = aⁿ bᵏ y`, so `x = aⁿ c` since `b` is regular modulo `a`.
  have hbk : b ^ k • (b ^ m • x - a ^ n • y) = 0 :=
    (ha.pow k).right_eq_zero_of_smul (by rwa [smul_smul, ← mul_pow])
  have hxn : x ∈ a ^ n • (⊤ : Submodule R M) := by
    refine (Submodule.Quotient.mk_eq_zero _).1
      ((h.isSMulRegular_quotSMulTop_pow n (k + m)).right_eq_zero_of_smul ?_)
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add, smul_comm (b ^ k)] at hbk
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hbk]
    exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial
  obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hxn
  -- Now `s` and `c` agree on `D(a)`, hence on `U`, as `aⁿ` acts invertibly on `M~(D(a))`.
  refine ⟨c, res_injective_of_isSMulRegular haU ha inf_le_right ?_⟩
  have hc : (structureSheafInType R M).obj.map (homOfLE haU).op (toOpenₗ R M U c) =
      toOpenₗ R M (basicOpen a) c := by
    rw [toOpenₗ_eq_const, toOpenₗ_eq_const, res_const]
  refine IsLocalizedModule.smul_injective (toOpenₗ R M (basicOpen a))
    (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) ?_
  simp only [hc, hx, Submonoid.smul_def, map_smul]

/-- Let `M` be a finite module over a Noetherian ring `R` and `U` an open subset of `Spec R` such
that `depth M_p ≥ 2` for every prime `p ∉ U`. Then there is a weakly `M`-regular sequence `a, b`
with `D(a), D(b) ⊆ U`, taken from the vanishing ideal of the complement of `U`. -/
theorem exists_isWeaklyRegular_basicOpen_le_of_two_le_depth [IsNoetherianRing R]
    [Module.Finite R M] (U : Opens (PrimeSpectrum.Top R))
    (h : ∀ p : PrimeSpectrum R, p ∉ U → 2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M))) :
    ∃ a b : R, IsWeaklyRegular M [a, b] ∧ basicOpen a ≤ U ∧ basicOpen b ≤ U := by
  -- The vanishing ideal of the closed set `Spec R ∖ U` contains a weakly `M`-regular pair.
  let I := PrimeSpectrum.vanishingIdeal (U : Set (PrimeSpectrum.Top R))ᶜ
  obtain ⟨rs, hlen, hmem, hreg⟩ := exists_isWeaklyRegular_of_le_depth_localizedModule I 2
    fun p _ hle ↦ h ⟨p, ‹_›⟩ <| by
      have hp : (⟨p, ‹_›⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.zeroLocus (I : Set R) := hle
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hp
      exact U.isOpen.isClosed_compl.closure_subset hp
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
  have hD (r : R) (hr : r ∈ [a, b]) : basicOpen r ≤ U := fun q hq ↦ by
    by_contra hqU
    exact hq ((PrimeSpectrum.mem_vanishingIdeal _ _).1 (hmem r hr) q hqU)
  exact ⟨a, b, hreg, hD a (by simp), hD b (by simp)⟩

/-- **Hartogs principle for the structure sheaf of a module.** Let `M` be a finite module over a
Noetherian ring `R` and `U` an open subset of `Spec R` such that `depth M_p ≥ 2` for every prime
`p ∉ U`. Then every section of `M~` over `U` comes from a unique element of `M`. -/
theorem toOpenₗ_bijective_of_two_le_depth [IsNoetherianRing R] [Module.Finite R M]
    (U : Opens (PrimeSpectrum.Top R))
    (h : ∀ p : PrimeSpectrum R, p ∉ U → 2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M))) :
    Function.Bijective (toOpenₗ R M U) :=
  have ⟨_, _, hreg, ha, hb⟩ := exists_isWeaklyRegular_basicOpen_le_of_two_le_depth U h
  toOpenₗ_bijective_of_isWeaklyRegular hreg ha hb

end StructureSheaf

/-- Restriction of sections of `Spec R` from `Spec R` to an open `U` is bijective exactly when the
map `R → 𝒪(U)` is. -/
theorem Spec.presheaf_map_leTop_bijective_iff {R : Type u} [CommRing R]
    (U : (Spec (.of R)).Opens) :
    Function.Bijective ((Spec (.of R)).presheaf.map U.leTop.op) ↔
      Function.Bijective (toOpenₗ R R U) := by
  -- The restriction maps of `Spec R` are by definition those of `structureSheafInType R R`, which
  -- send the constant section `toOpenₗ R R ⊤ r` to `toOpenₗ R R U r`.
  have h : ⇑(toOpenₗ R R U) = (Spec (.of R)).presheaf.map U.leTop.op ∘ toOpenₗ R R ⊤ := rfl
  rw [h]
  exact (Function.Bijective.of_comp_iff _ (toOpenₗ_top_bijective (R := R) (M := R))).symm

variable {R : CommRingCat.{u}}

/-- **Algebraic Hartogs principle for `M~` on `Spec R`.** Let `a, b` be a weakly `M`-regular
sequence. If `D(a)` and `D(b)` lie in the open subset `U` of `Spec R`, then `M → M~(U)` is
bijective. -/
theorem tilde_toOpen_bijective_of_isWeaklyRegular (M : ModuleCat.{u} R) {U : (Spec R).Opens}
    {a b : R} (h : IsWeaklyRegular M [a, b]) (haU : PrimeSpectrum.basicOpen a ≤ U)
    (hbU : PrimeSpectrum.basicOpen b ≤ U) : Function.Bijective (tilde.toOpen M U).hom :=
  -- By definition, `tilde.toOpen M U` is `toOpenₗ R M U` followed by an isomorphism of modules of
  -- sections; the composite is unfolded by `exact`, as Mathlib states no lemma for it.
  ((tilde.modulesSpecToSheafIso M).app _).symm.toLinearEquiv.bijective.comp
    (StructureSheaf.toOpenₗ_bijective_of_isWeaklyRegular h haU hbU)

/-- **Hartogs principle for `M~` on `Spec R`.** Let `M` be a finite module over a Noetherian ring
`R` and `U` an open subset of `Spec R` such that `depth M_p ≥ 2` for every prime `p ∉ U`. Then
`M → M~(U)` is bijective: every section of `M~` over `U` comes from a unique element of `M`.
Stacks, Lemma 31.5.11 (0E9I), for the affine scheme `Spec R` and `M~`, with `M_p` the stalk
of `M~` at `p`. -/
@[stacks 0E9I "affine case"]
theorem tilde_toOpen_bijective_of_two_le_depth [IsNoetherianRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] (U : (Spec R).Opens)
    (h : ∀ p : PrimeSpectrum R, p ∉ U → 2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M))) :
    Function.Bijective (tilde.toOpen M U).hom :=
  have ⟨_, _, hreg, ha, hb⟩ :=
    StructureSheaf.exists_isWeaklyRegular_basicOpen_le_of_two_le_depth U h
  tilde_toOpen_bijective_of_isWeaklyRegular M hreg ha hb

/-- Let `C` be a flat `R`-algebra and `W` an open subset of `Spec R` containing `D(a)` and `D(b)`
for a weakly regular sequence `a, b` on `R`. Then restriction of global sections
`Γ(Spec C, 𝒪) → Γ(Spec C ×_{Spec R} W, 𝒪)` is an isomorphism. -/
theorem isIso_appTop_pullback_fst_ι_of_isWeaklyRegular (C : Type u) [CommRing C] [Algebra R C]
    [Module.Flat R C] (W : (Spec R).Opens) {a b : R} (hab : IsWeaklyRegular R [a, b])
    (ha : PrimeSpectrum.basicOpen a ≤ W) (hb : PrimeSpectrum.basicOpen b ≤ W) :
    IsIso (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R C))) W.ι).appTop := by
  set f := Spec.map (CommRingCat.ofHom (algebraMap R C))
  rw [← pullbackRestrictIsoRestrict_hom_ι, Scheme.Hom.comp_appTop]
  suffices IsIso (f ⁻¹ᵁ W).ι.appTop from
    have : IsIso (pullbackRestrictIsoRestrict f W).hom.appTop :=
      inferInstanceAs (IsIso ((pullbackRestrictIsoRestrict f W).hom.app ⊤))
    inferInstance
  -- The preimage of `W` contains the basic opens of the images of `a` and `b`.
  have hD {r : R} (hr : PrimeSpectrum.basicOpen r ≤ W) :
      PrimeSpectrum.basicOpen (algebraMap R C r) ≤ (f ⁻¹ᵁ W).ι ''ᵁ ⊤ := by
    rw [Scheme.Opens.ι_image_top]
    exact fun p hp ↦ hr hp
  have hreg : IsWeaklyRegular C [algebraMap R C a, algebraMap R C b] := by
    simpa using hab.of_flat (S := C)
  have hbij := AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_isWeaklyRegular hreg
    (hD ha) (hD hb)
  rw [ConcreteCategory.isIso_iff_bijective, Scheme.Opens.ι_appTop]
  exact (Spec.presheaf_map_leTop_bijective_iff _).mpr hbij

end TauCeti.AlgebraicGeometry
