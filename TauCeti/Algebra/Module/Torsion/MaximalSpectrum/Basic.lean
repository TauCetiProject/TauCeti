/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import TauCeti.RingTheory.Artinian.Quotient

/-!
# Primary components at the maximal ideals

Let `M` be a module over a commutative ring `R`. For a maximal ideal `𝔐` of `R`, the primary
component `Γ_𝔐(M)` is the submodule of elements killed by a power of `𝔐`
(`Ideal.primaryComponent`). This file describes the modules that are the sum of these components,
such as a module in which every element generates a submodule of finite length, for instance a
finite module, or a union of finite submodules.

Distinct maximal ideals are coprime, so the components `Γ_𝔐(M)` are always independent. When
they span `M`, the module is their internal direct sum, and the localization of `M` at `𝔐` is
`Γ_𝔐(M)`: an element outside `𝔐` acts bijectively on `Γ_𝔐(M)`, while every other component dies
in the localization at `𝔐`. More generally, the `I`-primary component of such a module, for an
ideal `I`, is the sum of the components `Γ_𝔐(M)` over the maximal ideals `𝔐` containing `I`.

For a module that is a union of finite submodules, the residue field `R ⧸ 𝔐` of a maximal ideal
with `Γ_𝔐(M) ≠ 0` is finite, and a finite module has only finitely many nonzero components. This
is the form in which Hecke algebras act on the cohomology of locally symmetric spaces and of Igusa
varieties with torsion coefficients, where localizing at a maximal ideal of the Hecke algebra
extracts a direct summand. The comparison with the maximal ideals of a ring acting through `R`,
such as a subalgebra of a Hecke algebra, is in
`TauCeti.Algebra.Module.Torsion.MaximalSpectrum.Comap`.

## Main results

* `Ideal.isUnit_algebraMap_end_primaryComponent`: an element outside a maximal ideal `𝔐` acts
  bijectively on `Γ_𝔐(M)`.
* `Ideal.exists_notMem_smul_eq_zero_of_mem_iSup_primaryComponent`: an element of a sum of primary
  components of ideals not contained in a prime `P` is killed by an element outside `P`.
* `MaximalSpectrum.iSupIndep_primaryComponent`: the components `Γ_𝔐(M)` are independent.
* `MaximalSpectrum.iSup_primaryComponent_eq_top`: they span `M` when every element of `M`
  generates an Artinian submodule.
* `MaximalSpectrum.iSup_primaryComponent_eq_top_of_finite`: so do the components at the maximal
  ideals of any ring acting through `R`, when `M` is a union of finite `R`-submodules.
* `MaximalSpectrum.isInternal_primaryComponent`: `M` is then their internal direct sum.
* `Ideal.primaryComponent_eq_iSup_maximalSpectrum`: the `I`-primary component is then the sum of
  the `Γ_𝔐(M)` for `I ≤ 𝔐`.
* `MaximalSpectrum.bijective_comp_subtype_primaryComponent`: the localization map at `𝔐`
  restricts to a bijection from `Γ_𝔐(M)`, so `MaximalSpectrum.primaryComponentEquivLocalizedModule`
  identifies `Γ_𝔐(M)` with the localized module, and `M_𝔐 ≠ 0` exactly when `Γ_𝔐(M) ≠ 0`
  (`MaximalSpectrum.nontrivial_localizedModule_iff`).
* `MaximalSpectrum.finite_quotient_of_primaryComponent_ne_bot`: for a union of finite submodules,
  the residue field of a maximal ideal with nonzero component is finite.
* `MaximalSpectrum.finite_setOf_primaryComponent_ne_bot`: a noetherian module, such as a finite
  one, has only finitely many nonzero components.

## References

* The Stacks Project, Lemma 10.53.6, Tag 00JB.
-/

public section

open Submodule

variable {R M : Type*} [CommRing R]

namespace Ideal

section AddCommMonoid

variable [AddCommMonoid M] [Module R M]

/-- **An element outside a maximal ideal `𝔐` acts bijectively on `Γ_𝔐(M)`**, the elements of `M`
killed by a power of `𝔐`. -/
theorem isUnit_algebraMap_end_primaryComponent {𝔐 : Ideal R} [𝔐.IsMaximal] {s : R} (hs : s ∉ 𝔐) :
    IsUnit (algebraMap R (Module.End R (𝔐.primaryComponent M)) s) := by
  -- Modulo `𝔐 ^ n` the element `s` is invertible: `1 = a * s + i` with `i ∈ 𝔐 ^ n`.
  have key (n : ℕ) : ∃ a : R, ∀ x ∈ torsionBySet R M ↑(𝔐 ^ n), (a * s) • x = x := by
    obtain ⟨a, i, hi, h⟩ := IsMaximal.exists_inv_pow 𝔐 hs n
    refine ⟨a, fun x hx ↦ ?_⟩
    rw [← add_zero ((a * s) • x), ← (mem_torsionBySet_iff _ _).mp hx ⟨i, hi⟩, ← add_smul, h,
      one_smul]
  have mem (x : 𝔐.primaryComponent M) (n : ℕ) :
      ∃ k ≥ n, (x : M) ∈ torsionBySet R M ↑(𝔐 ^ k) := by
    obtain ⟨k, hk⟩ := (primaryComponent_mem M 𝔐 x).mp x.property
    exact ⟨k + n, by omega, torsionBySet_le_torsionBySet_of_subset
      (Ideal.pow_le_pow_right (by omega)) hk⟩
  refine (Module.End.isUnit_iff _).mpr ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨k, -, hx⟩ := mem x 0
    obtain ⟨l, hl, hy⟩ := mem y k
    obtain ⟨a, ha⟩ := key l
    have hx' := torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_pow_right hl) hx
    simp only [Module.algebraMap_end_apply] at hxy
    have hxy' : s • (x : M) = s • (y : M) := congrArg Subtype.val hxy
    refine Subtype.ext ?_
    rw [← ha _ hx', ← ha _ hy, mul_smul, mul_smul, hxy']
  · obtain ⟨k, -, hx⟩ := mem x 0
    obtain ⟨a, ha⟩ := key k
    exact ⟨a • x, Subtype.ext (by
      rw [Module.algebraMap_end_apply, ← mul_smul, mul_comm, coe_smul, ha _ hx])⟩

/-- An element of a sum of primary components of ideals `p i`, none of which is contained in the
prime ideal `P`, is killed by an element outside `P`. -/
theorem exists_notMem_smul_eq_zero_of_mem_iSup_primaryComponent {ι : Type*} {p : ι → Ideal R}
    {P : Ideal R} [P.IsPrime] (hp : ∀ i, ¬p i ≤ P) {x : M}
    (hx : x ∈ ⨆ i, (p i).primaryComponent M) : ∃ s ∉ P, s • x = 0 := by
  obtain ⟨t, ht⟩ := exists_mem_torsionBySet_prod_of_mem_iSup_primaryComponent hx
  have hle : ¬(t.map p).prod ≤ P := by
    rw [IsPrime.multiset_prod_map_le _ ‹_›]
    exact fun ⟨i, _, hi⟩ ↦ hp i hi
  obtain ⟨s, hs, hsP⟩ := not_le_iff_exists_mem_notMem.mp hle
  exact ⟨s, hsP, (mem_torsionBySet_iff _ _).mp ht ⟨s, hs⟩⟩

end AddCommMonoid

end Ideal

namespace MaximalSpectrum

section AddCommMonoid

variable [AddCommMonoid M] [Module R M]

variable (R M) in
/-- **The primary components at distinct maximal ideals are independent**, since distinct maximal
ideals are coprime. -/
theorem iSupIndep_primaryComponent :
    iSupIndep fun 𝔐 : MaximalSpectrum R ↦ 𝔐.asIdeal.primaryComponent M :=
  Ideal.iSupIndep_primaryComponent_of_pairwise_isCoprime (p := asIdeal) fun _ _ h ↦
    isCoprime_of_ne h

/-- **The localization at a maximal ideal `𝔐` of a module that is the sum of its primary
components at the maximal ideals is its component `Γ_𝔐(M)`**: any localization map at `𝔐`
restricts to a bijection from `Γ_𝔐(M)`. -/
theorem bijective_comp_subtype_primaryComponent
    (h : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤) (𝔐 : MaximalSpectrum R)
    {M' : Type*} [AddCommMonoid M'] [Module R M'] (f : M →ₗ[R] M')
    [IsLocalizedModule 𝔐.asIdeal.primeCompl f] :
    Function.Bijective (f ∘ₗ (𝔐.asIdeal.primaryComponent M).subtype) := by
  have hunit (s : 𝔐.asIdeal.primeCompl) :=
    Ideal.isUnit_algebraMap_end_primaryComponent (M := M) (𝔐 := 𝔐.asIdeal) s.property
  refine ⟨fun x y hxy ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := 𝔐.asIdeal.primeCompl) (f := f) hxy
    exact (Module.End.isUnit_iff _).mp (hunit c) |>.injective (Subtype.ext hc)
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj 𝔐.asIdeal.primeCompl f m
  -- Split `x` into its `𝔐`-component `y` and a sum `z` of the other components.
  have hx : x ∈ 𝔐.asIdeal.primaryComponent M ⊔
      ⨆ (𝔐' : MaximalSpectrum R) (_ : 𝔐' ≠ 𝔐), 𝔐'.asIdeal.primaryComponent M := by
    rw [← iSup_split_single (fun 𝔐' : MaximalSpectrum R ↦ 𝔐'.asIdeal.primaryComponent M) 𝔐, h]
    exact mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
  rw [iSup_subtype'] at hz
  obtain ⟨c, hc, hcz⟩ := Ideal.exists_notMem_smul_eq_zero_of_mem_iSup_primaryComponent
    (P := 𝔐.asIdeal) (fun 𝔐' hle ↦ 𝔐'.property (MaximalSpectrum.ext
      (𝔐'.val.isMaximal.eq_of_le 𝔐.isMaximal.ne_top hle))) hz
  have hfz : f z = 0 := by
    have hu := IsLocalizedModule.map_units f (⟨c, hc⟩ : 𝔐.asIdeal.primeCompl)
    exact (Module.End.isUnit_iff _).mp hu |>.injective (by simp [← map_smul, hcz])
  obtain ⟨y', hy'⟩ := (Module.End.isUnit_iff _).mp (hunit s) |>.surjective ⟨y, hy⟩
  refine ⟨y', (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f s) |>.injective ?_⟩
  have hs' : (s : R) • m = f y := by
    rw [← Submonoid.smul_def, hs, map_add, hfz, add_zero]
  simp only [Module.algebraMap_end_apply] at hy' ⊢
  rw [hs', LinearMap.comp_apply, subtype_apply, ← map_smul, ← coe_smul, hy']

/-- **The component `Γ_𝔐(M)` of a module that is the sum of its primary components at the maximal
ideals is its localization at `𝔐`**, by the localization map. -/
noncomputable def primaryComponentEquivLocalizedModule
    (h : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤) (𝔐 : MaximalSpectrum R) :
    𝔐.asIdeal.primaryComponent M ≃ₗ[R] LocalizedModule 𝔐.asIdeal.primeCompl M :=
  .ofBijective _ (bijective_comp_subtype_primaryComponent h 𝔐 (LocalizedModule.mkLinearMap _ M))

@[simp]
theorem primaryComponentEquivLocalizedModule_apply
    (h : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤) (𝔐 : MaximalSpectrum R)
    (x : 𝔐.asIdeal.primaryComponent M) :
    primaryComponentEquivLocalizedModule h 𝔐 x = LocalizedModule.mk (x : M) 1 := by
  rw [primaryComponentEquivLocalizedModule, LinearEquiv.ofBijective_apply]
  rfl

/-- For a module that is the sum of its primary components at the maximal ideals, the
localization at a maximal ideal `𝔐` is nontrivial exactly when `Γ_𝔐(M) ≠ 0`. -/
theorem nontrivial_localizedModule_iff
    (h : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤) (𝔐 : MaximalSpectrum R) :
    Nontrivial (LocalizedModule 𝔐.asIdeal.primeCompl M) ↔
      𝔐.asIdeal.primaryComponent M ≠ ⊥ := by
  rw [(primaryComponentEquivLocalizedModule h 𝔐).symm.nontrivial_congr, ne_eq,
    ← subsingleton_iff_eq_bot, not_subsingleton_iff_nontrivial]

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup M] [Module R M]

variable (R M) in
/-- **A module in which every element generates an Artinian submodule is the sum of its primary
components at the maximal ideals.** This applies to a union of finite submodules. -/
theorem iSup_primaryComponent_eq_top (hM : ∀ x : M, IsArtinian R (R ∙ x)) :
    ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤ := by
  refine eq_top_iff'.mpr fun x ↦ ?_
  have : IsArtinian R (R ⧸ Ideal.torsionOf R M x) :=
    isArtinian_of_linearEquiv (Ideal.quotTorsionOfEquivSpanSingleton R M x).symm
  have : IsArtinianRing (R ⧸ Ideal.torsionOf R M x) := isArtinian_of_tower R this
  obtain ⟨t, ht⟩ := (Ideal.torsionOf R M x).exists_multiset_prod_le_of_isArtinianRing_quotient
  exact (Ideal.mem_iSup_primaryComponent_iff (p := asIdeal) fun _ _ h ↦ isCoprime_of_ne h).mpr
    ⟨t, (mem_torsionBySet_iff _ _).mpr fun a ↦
      (Ideal.mem_torsionOf_iff x (a : R)).mp (ht a.property)⟩

variable (R) in
/-- **A union of finite `R`-submodules is the sum of its primary components at the maximal ideals
of any ring `A` acting through `R`**, for instance of `R` itself: every element generates a finite
`A`-submodule. -/
theorem iSup_primaryComponent_eq_top_of_finite {A : Type*} [CommRing A] [Algebra A R] [Module A M]
    [IsScalarTower A R M] (hM : ∀ x : M, Finite (R ∙ x)) :
    ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤ := by
  refine iSup_primaryComponent_eq_top A M fun x ↦ ?_
  have hle : A ∙ x ≤ (R ∙ x).restrictScalars A := span_le_restrictScalars A R {x}
  have : Finite (A ∙ x) := .of_injective (fun y ↦ (⟨y, hle y.property⟩ : R ∙ x))
    fun y z h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  exact isArtinian_of_finite

/-- **A module that is the sum of its primary components at the maximal ideals is their internal
direct sum.** -/
theorem isInternal_primaryComponent [DecidableEq (MaximalSpectrum R)]
    (h : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤) :
    DirectSum.IsInternal fun 𝔐 : MaximalSpectrum R ↦ 𝔐.asIdeal.primaryComponent M :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_primaryComponent R M) h

/-- **For a module that is a union of finite submodules, a maximal ideal `𝔐` with `Γ_𝔐(M) ≠ 0`
has finite residue field.** -/
theorem finite_quotient_of_primaryComponent_ne_bot (hM : ∀ x : M, Finite (R ∙ x))
    {𝔐 : MaximalSpectrum R} (h : 𝔐.asIdeal.primaryComponent M ≠ ⊥) : Finite (R ⧸ 𝔐.asIdeal) := by
  rw [Ne, Ideal.primaryComponent_eq_bot_iff_torsionBySet_eq_bot] at h
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp h
  have hle : 𝔐.asIdeal ≤ Ideal.torsionOf R M z := fun a ha ↦
    (Ideal.mem_torsionOf_iff z a).mpr ((mem_torsionBySet_iff _ _).mp hz ⟨a, ha⟩)
  have heq : 𝔐.asIdeal = Ideal.torsionOf R M z :=
    𝔐.isMaximal.eq_of_le (by rwa [Ne, Ideal.torsionOf_eq_top_iff]) hle
  rw [heq]
  exact .of_equiv _ (Ideal.quotTorsionOfEquivSpanSingleton R M z).symm.toEquiv

/-- **A noetherian module, for instance a finite one, has only finitely many nonzero primary
components at the maximal ideals.** -/
theorem finite_setOf_primaryComponent_ne_bot [IsNoetherian R M] :
    {𝔐 : MaximalSpectrum R | 𝔐.asIdeal.primaryComponent M ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_primaryComponent R M)

end AddCommGroup

end MaximalSpectrum

namespace Ideal

variable [AddCommGroup M] [Module R M]

/-- **For a module that is the sum of its primary components at the maximal ideals, the
`I`-primary component is the sum of the components `Γ_𝔐(M)` over the maximal ideals `𝔐`
containing `I`.** -/
theorem primaryComponent_eq_iSup_maximalSpectrum
    (h : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤) (I : Ideal R) :
    I.primaryComponent M =
      ⨆ (𝔐 : MaximalSpectrum R) (_ : I ≤ 𝔐.asIdeal), 𝔐.asIdeal.primaryComponent M := by
  have hge : ⨆ (𝔐 : MaximalSpectrum R) (_ : I ≤ 𝔐.asIdeal), 𝔐.asIdeal.primaryComponent M ≤
      I.primaryComponent M := iSup₂_le fun 𝔐 hI x hx ↦ by
    obtain ⟨n, hn⟩ := (primaryComponent_mem M _ x).mp hx
    exact (primaryComponent_mem M I x).mpr
      ⟨n, torsionBySet_le_torsionBySet_of_subset (Ideal.pow_right_mono hI n) hn⟩
  refine le_antisymm (fun x hx ↦ ?_) hge
  have hx' : x ∈ (⨆ (𝔐 : MaximalSpectrum R) (_ : I ≤ 𝔐.asIdeal), 𝔐.asIdeal.primaryComponent M) ⊔
      ⨆ (𝔐 : MaximalSpectrum R) (_ : ¬I ≤ 𝔐.asIdeal), 𝔐.asIdeal.primaryComponent M := by
    rw [← iSup_split (fun 𝔐 : MaximalSpectrum R ↦ 𝔐.asIdeal.primaryComponent M), h]
    exact mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx'
  rw [iSup_subtype'] at hz
  -- The part `z` outside the components over `I` lies in `Γ_I(M)` and is killed by a product of
  -- maximal ideals coprime to `I`, so it vanishes.
  suffices z = 0 by rwa [this, add_zero]
  have hzI : z ∈ I.primaryComponent M := by
    simpa using sub_mem hx (hge hy)
  obtain ⟨n, hn⟩ := (primaryComponent_mem M I z).mp hzI
  obtain ⟨t, ht⟩ := exists_mem_torsionBySet_prod_of_mem_iSup_primaryComponent hz
  refine disjoint_def.mp (disjoint_torsionBySet_ideal (sup_multiset_prod_eq_top fun q hq ↦ ?_))
    z hn ht
  obtain ⟨𝔐, -, rfl⟩ := Multiset.mem_map.mp hq
  exact pow_sup_eq_top (sup_comm 𝔐.val.asIdeal I ▸
    𝔐.val.isMaximal.out.2 _ (left_lt_sup.mpr 𝔐.property))

end Ideal
